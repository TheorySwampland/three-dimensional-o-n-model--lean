module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Bitwise

/-! The partitions of the nine directions into coplanar groups,
positive/rankgraph.md (1). A set of directions is a number below 512 with one
binary digit per direction. All partitions are visited by the kernel. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

/-- The ranks of the 512 sets of directions, two binary digits each. -/
def code : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeefffffffffffffffffffffffefffffffefffffffffffefffefffffffefffeeee9fffffffffffffffffffffffffffefffefffffffefffffffefffffffefffeeee9fffffffffffffafafffffffefffefae9fffffffefffefae9ffaafea9fea9e994

/-- The rank of a set of directions. -/
def rankCode (m : ℕ) : ℕ := code >>> (2*m) % 4

/-- The partitions which arise when a new direction joins a group or is alone. -/
def join (b : ℕ) : List ℕ → List (List ℕ)
  | [] => [[b]]
  | x :: L => bif Nat.ble (rankCode (x ||| b)) 2 then ((x ||| b) :: L) :: (join b L).map (x :: ·)
      else (join b L).map (x :: ·)

/-- The sum over the subsets of the groups of the rank of the union with the weight `w`. -/
def total (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], m, s => w s * rankCode m
  | x :: L, m, s => total w L m s + total w L (m ||| x) (s+1)

/-- Every pair of the diagonals of a coordinate plane is in one group. -/
def paired (L : List ℕ) : Bool :=
  [384, 96, 24].all fun d => L.any fun m => Nat.beq (m &&& d) d

/-- The bound at a full partition. -/
def leaf (L : List ℕ) : Bool :=
  let j := L.length
  let t := total (fun s => s.factorial * (j-s).factorial) L 0 0
  bif Nat.beq j 3 then Nat.ble 48 t && paired L
    else Nat.ble 4 j && Nat.ble (31 * (j+1).factorial) (15 * t)

/-- The bound at all partitions which extend a partition of the directions before `9-k`. -/
def check : ℕ → List ℕ → Bool
  | 0, L => leaf L
  | k+1, L => (join (2^(8-k)) L).all (check k)

theorem check_all : check 9 [] = true := by
  decide +kernel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
