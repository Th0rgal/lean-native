namespace LeanNative.RV32Packet

def header (packet : ByteArray) (channel sequence : UInt32) (room : 3 < packet.size) : ByteArray :=
  let tagged := packet.set 0 (channel ^^^ sequence).toUInt8 (by omega)
  tagged.set 3 (sequence >>> 8).toUInt8 (by
    change 3 < tagged.data.size
    rw [ByteArray.data_set, Array.size_set]
    exact room)

end LeanNative.RV32Packet
