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
    // Allocate input for every dispatched lane. Sentinel checks exercise the guarded output.
    let values: [UInt32] = [3, 0, 7, 11, 5, 9, 2, 1]
    let bytes = values.count * MemoryLayout<UInt32>.stride
    let sentinel: UInt32 = 0x7badcafe
    guard let input = device.makeBuffer(length: bytes, options: .storageModeShared),
          let output = device.makeBuffer(length: bytes, options: .storageModeShared) else {
        throw SmokeFailure("failed to allocate shared buffers")
    }
    values.withUnsafeBytes { input.contents().copyMemory(from: $0.baseAddress!, byteCount: bytes) }
    let words = output.contents().bindMemory(to: UInt32.self, capacity: values.count)
    for count in [0, 1, 5, values.count] {
        for lane in values.indices { words[lane] = sentinel }
        guard let command = queue.makeCommandBuffer(),
              let encoder = command.makeComputeCommandEncoder() else {
            throw SmokeFailure("failed to encode GPU command")
        }
        var n = UInt32(count)
        encoder.setComputePipelineState(pipeline)
        encoder.setBuffer(input, offset: 0, index: 0)
        encoder.setBuffer(output, offset: 0, index: 1)
        encoder.setBytes(&n, length: MemoryLayout<UInt32>.size, index: 2)
        let grid = MTLSize(width: values.count, height: 1, depth: 1)
        encoder.dispatchThreadgroups(MTLSize(width: 1, height: 1, depth: 1), threadsPerThreadgroup: grid)
        encoder.endEncoding()
        command.commit()
        command.waitUntilCompleted()
        guard command.status == .completed else {
            throw SmokeFailure("GPU dispatch failed: \(String(describing: command.error))")
        }
        for lane in values.indices {
            let expected = lane < count ? values[lane] + values[lane] : sentinel
            guard words[lane] == expected else {
                throw SmokeFailure("n=\(count) lane=\(lane) expected=\(expected) actual=\(words[lane])")
            }
        }
    }
    print("Metal map smoke passed on \(device.name): CPU outputs and untouched tail at n=0,1,5,8")
}

guard CommandLine.arguments.count == 2 else { throw SmokeFailure("expected shader path") }
try checkMap(shader: String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8))
