module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Primitive

/-!
# The two alternating sums on a finite sensor table

The mixed coefficients are given in the sensors' own frames. Entries
on repeated labels are allowed, since their alternating contractions
vanish. This permits using the same cumulant array on all tuples.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

structure Table (α : Type*) where
  pos : α → Point 2
  one : α → Label → ℝ
  pair : α → α → Label → Label → ℝ
  triple : α → α → α → Label → Label → Label → ℝ
  swap : ∀ i j b c, pair j i c b = pair i j b c
  exchange : ∀ i j k b c d, triple j i k c b d = triple i j k b c d
  cycle : ∀ i j k b c d, triple j k i c d b = triple i j k b c d

abbrev PairForm := Probe → Probe → ℝ
abbrev TripleForm := Probe → Probe → Probe → ℝ

namespace Table
variable {α : Type*} (D : Table α)

def test (i : α) (b : Label) := globalProbe (D.pos i) b

def read (i : α) (X : Motion) : ℝ :=
  ∑ a, value (D.test i a) X * D.one i a

def readPair (i j : α) (T : PairForm) : ℝ :=
  ∑ a, ∑ b, T (D.test i a) (D.test j b) * D.pair i j a b

def readTriple (i j k : α) (T : TripleForm) : ℝ :=
  ∑ a, ∑ b, ∑ c, T (D.test i a) (D.test j b) (D.test k c) * D.triple i j k a b c

theorem pair_swap (i j : α) {T : PairForm} (h : ∀ p q, T q p = -T p q) :
    D.readPair j i T = -D.readPair i j T := by
  rw [readPair, readPair, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D.swap i j a b, h, neg_mul]

theorem triple_swap (i j k : α) {T : TripleForm} (h : ∀ p q r, T q p r = -T p q r) :
    D.readTriple j i k T = -D.readTriple i j k T := by
  rw [readTriple, readTriple, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [D.exchange i j k a b c, h, neg_mul]

theorem triple_cycle (i j k : α) {T : TripleForm} (h : ∀ p q r, T q r p = T p q r) :
    D.readTriple j k i T = D.readTriple i j k T := by
  rw [readTriple, readTriple, Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [D.cycle i j k a b c, h]

theorem readPair_sub (i j : α) (T U : PairForm) :
    D.readPair i j (fun p q => T p q - U p q) = D.readPair i j T - D.readPair i j U := by
  simp only [readPair, sub_mul, Finset.sum_sub_distrib]

theorem readTriple_sub (i j k : α) (T U : TripleForm) :
    D.readTriple i j k (fun p q r => T p q r - U p q r) =
      D.readTriple i j k T - D.readTriple i j k U := by
  simp only [readTriple, sub_mul, Finset.sum_sub_distrib]

theorem readTriple_add (i j k : α) (T U : TripleForm) :
    D.readTriple i j k (fun p q r => T p q r + U p q r) =
      D.readTriple i j k T + D.readTriple i j k U := by
  simp only [readTriple, add_mul, Finset.sum_add_distrib]

variable [Fintype α]

/-- Bracket defect for a total motion with one mixed derivative. -/
def defectPair (j : α) (T : PairForm) : ℝ :=
  (∑ i, D.readPair i j T) - D.read j (boundary T)

/-- Bracket defect for a total motion with two mixed derivatives. -/
def defectTriple (j k : α) (T : TripleForm) : ℝ :=
  (∑ i, D.readTriple i j k T) - D.readPair j k (faceBoundary T)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
