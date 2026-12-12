import CIL.Safety.MethodContract
import CIL.Safety.StaticWorld

/-!
# Published UInt256 contracts

The contracts that `export-contracts` publishes for the static `UInt256` methods, for callers
that import them instead of extracting `Nethermind.Int256`. This module is the published
interface, so it imports only the LeanCIL framework.

A `UInt256` is four 64-bit limbs, least significant first, so its 32 bytes in memory are the
little-endian encoding of the word. Every operation is stated on `BitVec 256`, the EthLib
`U256`; `Nethermind.Int256.EthLib` proves each one equal to the EthLib instruction semantics.
-/

namespace Nethermind.Int256.Contracts

open CIL.Safety

/-- The word that the 32 bytes at `reference` hold, least significant byte first. -/
def word (memory : Memory) (reference : Reference) : BitVec 256 :=
  BitVec.ofNat 256 (byteNumber ((List.range 32).map
    fun i => (memory.cells reference.allocation (reference.offset + i)).bits))

/-- The 32 bytes a word is stored as. -/
def wordBytes (value : BitVec 256) : List (BitVec 8) := numberBytes value.toNat 32

/-- A buffer of one word at `reference`. -/
def wordView (reference : Reference) : ArgumentView := ⟨reference, 32⟩

/-- Readable inputs and writable outputs of one word each, which may overlap, and a valid static
    registry. -/
def Calling (memory : Memory) (inputs outputs : List Reference) : Prop :=
  ValidCall memory (inputs.map wordView) (outputs.map wordView) ∧ StaticWorldValid [] memory

/-- The arguments of `Method(in UInt256 left, in UInt256 right, out UInt256 output)`. -/
structure Binary where
  left : Reference
  right : Reference
  output : Reference

/-- The method returns, writes only `output`, and `output` holds `operation` of the initial
    operands. -/
def binary (operation : BitVec 256 → BitVec 256 → BitVec 256) : MethodContract Binary Unit where
  args input := [.reference (.address input.left), .reference (.address input.right),
    .reference (.address input.output)]
  results _ := []
  pre input memory := Calling memory [input.left, input.right] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ :=
    read final input.output 32 1 = .ok (wordBytes (operation (word initial input.left) (word initial input.right)))

/-- As `binary`, for a nonzero right operand. The EVM gives 0 for a zero divisor or modulus, and
    the caller handles that case: the method throws `DivideByZeroException` on it. -/
def nonzeroBinary (operation : BitVec 256 → BitVec 256 → BitVec 256) : MethodContract Binary Unit where
  args input := [.reference (.address input.left), .reference (.address input.right),
    .reference (.address input.output)]
  results _ := []
  pre input memory := Calling memory [input.left, input.right] [input.output] ∧ word memory input.right ≠ 0
  footprint input := [(input.output, 32)]
  post input initial final _ :=
    read final input.output 32 1 = .ok (wordBytes (operation (word initial input.left) (word initial input.right)))

/-- As `binary`, and the method also returns `flag` of the initial operands as a `bool`. -/
def reporting (operation : BitVec 256 → BitVec 256 → BitVec 256) (flag : BitVec 256 → BitVec 256 → Bool) :
    MethodContract Binary Bool where
  args input := [.reference (.address input.left), .reference (.address input.right),
    .reference (.address input.output)]
  results value := [.scalar (.i32 (if value then 1 else 0))]
  pre input memory := Calling memory [input.left, input.right] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final value :=
    value = flag (word initial input.left) (word initial input.right) ∧
    read final input.output 32 1 = .ok (wordBytes (operation (word initial input.left) (word initial input.right)))

/-- The arguments of `Method(in UInt256 input, out UInt256 output)`. -/
structure Unary where
  input : Reference
  output : Reference

/-- The method returns, writes only `output`, and `output` holds `operation` of the initial
    operand. -/
def unary (operation : BitVec 256 → BitVec 256) : MethodContract Unary Unit where
  args input := [.reference (.address input.input), .reference (.address input.output)]
  results _ := []
  pre input memory := Calling memory [input.input] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 = .ok (wordBytes (operation (word initial input.input)))

/-- The arguments of `Method(in UInt256 input, int count, out UInt256 output)`. -/
structure Shift where
  input : Reference
  count : BitVec 32
  output : Reference

/-- The method returns, writes only `output`, and `output` holds `operation` of the initial
    operand and the count. -/
def shift (operation : BitVec 256 → BitVec 32 → BitVec 256) : MethodContract Shift Unit where
  args input := [.reference (.address input.input), .scalar (.i32 input.count), .reference (.address input.output)]
  results _ := []
  pre input memory := Calling memory [input.input] [input.output]
  footprint input := [(input.output, 32)]
  post input initial final _ :=
    read final input.output 32 1 = .ok (wordBytes (operation (word initial input.input) input.count))

/-- The arguments of `bool Method(in UInt256 left, in UInt256 right)`. -/
structure Pair where
  left : Reference
  right : Reference

/-- The method returns `relation` of the operands as a `bool` and writes no caller memory. -/
def predicate (relation : BitVec 256 → BitVec 256 → Prop) [DecidableRel relation] :
    MethodContract Pair Bool where
  args input := [.reference (.address input.left), .reference (.address input.right)]
  results value := [.scalar (.i32 (if value then 1 else 0))]
  pre input memory := Calling memory [input.left, input.right] []
  footprint _ := []
  post input initial _ value := value = decide (relation (word initial input.left) (word initial input.right))

/-- The shift that `Lsh`/`Rsh` apply to a count: a count in `[0, 256)` shifts by that many bits,
    a count of 256 or more gives 0, and a negative count shifts by its value modulo 64 (0 when
    that is 0). -/
def shiftCount (count : BitVec 32) : Option Nat :=
  if count.toInt < 0 then
    if count.toNat % 64 = 0 then none else some (count.toNat % 64)
  else if count.toNat < 256 then some count.toNat else none

/-- `value` shifted left by `count`, as `shiftCount` reads it. -/
def shiftLeft (value : BitVec 256) (count : BitVec 32) : BitVec 256 :=
  match shiftCount count with
  | none => 0
  | some n => value <<< n

/-- `value` shifted right by `count`, as `shiftCount` reads it. -/
def shiftRight (value : BitVec 256) (count : BitVec 32) : BitVec 256 :=
  match shiftCount count with
  | none => 0
  | some n => value >>> n

/-- `value` read in two's complement and shifted right by `count`, as `shiftCount` reads it;
    a count it rejects leaves only the sign. -/
def arithmeticShiftRight (value : BitVec 256) (count : BitVec 32) : BitVec 256 :=
  match shiftCount count with
  | none => value.sshiftRight 256
  | some n => value.sshiftRight n

/-- `UInt256.Add`: the sum modulo 2^256. -/
def add : MethodContract Binary Unit := binary (· + ·)

/-- `UInt256.Subtract`: the difference modulo 2^256. -/
def subtract : MethodContract Binary Unit := binary (· - ·)

/-- `UInt256.Multiply`: the product modulo 2^256. -/
def multiply : MethodContract Binary Unit := binary (· * ·)

/-- `UInt256.AddOverflow`: the sum modulo 2^256, and whether the exact sum is 2^256 or more. -/
def addOverflow : MethodContract Binary Bool :=
  reporting (· + ·) fun left right => decide (2 ^ 256 ≤ left.toNat + right.toNat)

/-- `UInt256.SubtractUnderflow`: the difference modulo 2^256, and whether `left < right`. -/
def subtractUnderflow : MethodContract Binary Bool :=
  reporting (· - ·) fun left right => decide (left.toNat < right.toNat)

/-- `UInt256.And`. -/
def and : MethodContract Binary Unit := binary (· &&& ·)

/-- `UInt256.Or`. -/
def or : MethodContract Binary Unit := binary (· ||| ·)

/-- `UInt256.Xor`. -/
def xor : MethodContract Binary Unit := binary (· ^^^ ·)

/-- `UInt256.Not`. -/
def not : MethodContract Unary Unit := unary (~~~ ·)

/-- `UInt256.Lsh`. -/
def lsh : MethodContract Shift Unit := shift shiftLeft

/-- `UInt256.Rsh`. -/
def rsh : MethodContract Shift Unit := shift shiftRight

/-- `Int256.RightShift(in Int256, int, out Int256)`. -/
def sar : MethodContract Shift Unit := shift arithmeticShiftRight

/-- `UInt256.Divide`: the quotient rounded down. -/
def divide : MethodContract Binary Unit := nonzeroBinary (· / ·)

/-- `UInt256.Mod`: the remainder. -/
def modulo : MethodContract Binary Unit := nonzeroBinary (· % ·)

/-- The arguments of `Method(in UInt256 left, in UInt256 right, in UInt256 modulus, out UInt256 output)`. -/
structure Ternary where
  left : Reference
  right : Reference
  modulus : Reference
  output : Reference

/-- For a nonzero modulus, the method returns, writes only `output`, and `output` holds `operation`
    of the initial operands. The method throws `DivideByZeroException` on a zero modulus. -/
def nonzeroTernary (operation : BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256) :
    MethodContract Ternary Unit where
  args input := [.reference (.address input.left), .reference (.address input.right),
    .reference (.address input.modulus), .reference (.address input.output)]
  results _ := []
  pre input memory := Calling memory [input.left, input.right, input.modulus] [input.output] ∧
    word memory input.modulus ≠ 0
  footprint input := [(input.output, 32)]
  post input initial final _ := read final input.output 32 1 = .ok
    (wordBytes (operation (word initial input.left) (word initial input.right) (word initial input.modulus)))

/-- `UInt256.AddMod`: the sum modulo `m`, without wrapping first. -/
def addMod : MethodContract Ternary Unit :=
  nonzeroTernary fun x y m => BitVec.ofNat 256 ((x.toNat + y.toNat) % m.toNat)

/-- `UInt256.MultiplyMod`: the product modulo `m`, without wrapping first. -/
def mulMod : MethodContract Ternary Unit :=
  nonzeroTernary fun x y m => BitVec.ofNat 256 ((x.toNat * y.toNat) % m.toNat)

/-- `UInt256.op_LessThan(in UInt256, in UInt256)`. -/
def lessThan : MethodContract Pair Bool := predicate fun left right => left.toNat < right.toNat

/-- `UInt256.op_LessThanOrEqual(in UInt256, in UInt256)`. -/
def lessThanOrEqual : MethodContract Pair Bool := predicate fun left right => left.toNat ≤ right.toNat

/-- `UInt256.op_GreaterThan(in UInt256, in UInt256)`. -/
def greaterThan : MethodContract Pair Bool := predicate fun left right => left.toNat > right.toNat

/-- `UInt256.op_GreaterThanOrEqual(in UInt256, in UInt256)`. -/
def greaterThanOrEqual : MethodContract Pair Bool := predicate fun left right => left.toNat ≥ right.toNat

/-- `UInt256.op_Equality(in UInt256, in UInt256)`. -/
def equal : MethodContract Pair Bool := predicate fun left right => left = right

/-- `UInt256.op_Inequality(in UInt256, in UInt256)`. -/
def notEqual : MethodContract Pair Bool := predicate fun left right => left ≠ right

/-- `Int256.op_LessThan(in Int256, in Int256)`: two's-complement order. An `Int256` is its
    `UInt256` bits, so its operands are words too. -/
def signedLessThan : MethodContract Pair Bool := predicate fun left right => left.toInt < right.toInt

/-- `Int256.op_GreaterThan(in Int256, in Int256)`. -/
def signedGreaterThan : MethodContract Pair Bool := predicate fun left right => left.toInt > right.toInt

end Nethermind.Int256.Contracts
