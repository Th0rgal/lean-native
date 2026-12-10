import Foundation
import Metal

struct SmokeFailure: Error, CustomStringConvertible {
    let description: String
    init(_ message: String) { description = message }
}

func checkMap(shader: String) throws {
    guard let device = MTLCreateSystemDefaultDevice() else {
        throw SmokeFailure("Apple Metal device unavailable")
    }
    let options = MTLCompileOptions()
    options.languageVersion = .version3_0
    let library = try device.makeLibrary(source: shader, options: options)
    guard let kernel = library.makeFunction(name: "ln_double"),
          let queue = device.makeCommandQueue() else {
        throw SmokeFailure("missing ln_double entry point or Metal command queue")
    }
    let pipeline = try device.makeComputePipelineState(function: kernel)
    // Eight dispatched lanes. For each n the input buffer holds EXACTLY n elements (one
    // element when n = 0, since Metal cannot allocate an empty buffer), so a lane >= n that
    // read `in` would read past the end of its buffer. Lanes >= n must leave the sentinel.
    let values: [UInt32] = [3, 0, 7, 11, 5, 9, 2, 1]
    let lanes = values.count
    let sentinel: UInt32 = 0x7badcafe
    let outBytes = lanes * MemoryLayout<UInt32>.stride
    guard let output = device.makeBuffer(length: outBytes, options: .storageModeShared) else {
        throw SmokeFailure("failed to allocate output buffer")
    }
    let words = output.contents().bindMemory(to: UInt32.self, capacity: lanes)
    for count in [0, 1, 5, lanes] {
        let inCount = max(count, 1)
        let inBytes = inCount * MemoryLayout<UInt32>.stride
        guard let input = device.makeBuffer(length: inBytes, options: .storageModeShared) else {
            throw SmokeFailure("failed to allocate input buffer for n=\(count)")
        }
        values.withUnsafeBytes {
            input.contents().copyMemory(from: $0.baseAddress!, byteCount: inBytes)
        }
        for lane in 0..<lanes { words[lane] = sentinel }
        guard let command = queue.makeCommandBuffer(),
              let encoder = command.makeComputeCommandEncoder() else {
            throw SmokeFailure("failed to encode GPU command")
        }
        var n = UInt32(count)
        encoder.setComputePipelineState(pipeline)
        encoder.setBuffer(input, offset: 0, index: 0)
        encoder.setBuffer(output, offset: 0, index: 1)
        encoder.setBytes(&n, length: MemoryLayout<UInt32>.size, index: 2)
        let grid = MTLSize(width: lanes, height: 1, depth: 1)
        encoder.dispatchThreadgroups(MTLSize(width: 1, height: 1, depth: 1), threadsPerThreadgroup: grid)
        encoder.endEncoding()
        command.commit()
        command.waitUntilCompleted()
        guard command.status == .completed else {
            throw SmokeFailure("GPU dispatch failed: \(String(describing: command.error))")
        }
        for lane in 0..<lanes {
            let expected = lane < count ? values[lane] &+ values[lane] : sentinel
            guard words[lane] == expected else {
                throw SmokeFailure("n=\(count) lane=\(lane) expected=\(expected) actual=\(words[lane])")
            }
        }
    }
    print("Metal map smoke passed on \(device.name): 2*in[i] for i < n and untouched sentinel tail at n=0,1,5,8 (input sized exactly n)")
}

guard CommandLine.arguments.count == 2 else { throw SmokeFailure("expected shader path") }
try checkMap(shader: String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8))
