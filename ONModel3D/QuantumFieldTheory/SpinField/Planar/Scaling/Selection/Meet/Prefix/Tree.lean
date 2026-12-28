module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Law

/-! The tree of complete prefix labels and its exact conditional
probabilities under a true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω]

/-- One sequence of complete prefixes, including the initial
unobserved state and a final label that determines the whole record.
Intermediate alphabets can be different. -/
structure Tree (Ω : Type) where
  length : ℕ
  Key : ℕ → Type
  key : ∀ i, Ω → Key i
  prior : ∀ i, Key (i+1) → Key i
  forget : ∀ i x, prior i (key (i+1) x) = key i x
  root : ∀ x y, key 0 x = key 0 y
  final : Function.Injective (key length)

namespace Tree

variable (T : Tree Ω) (p : Law Ω)

def keys (i : ℕ) := values (T.key i)
def children (i : ℕ) (y : T.Key i) := (T.keys (i+1)).filter fun z => T.prior i z = y

def prob (i : ℕ) (y : T.Key i) := collect (T.key i) p.prob y

theorem mem (i : ℕ) (x : Ω) : T.key i x ∈ T.keys i := attained _ _

theorem previous {i : ℕ} {z : T.Key (i+1)} (hz : z ∈ T.keys (i+1)) :
    T.prior i z ∈ T.keys i := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  rw [T.forget]
  exact T.mem i x

theorem nonneg (i : ℕ) (y : T.Key i) : 0 ≤ T.prob p i y :=
  collect_nonneg _ _ _

theorem first (x : Ω) : T.prob p 0 (T.key 0 x) = 1 := by
  rw [prob, collect, filter_true_of_mem (fun y _ => T.root y x), p.mass]

theorem last (x : Ω) : T.prob p T.length (T.key T.length x) = p.prob x := by
  simp [prob, collect, T.final.eq_iff, sum_filter]

theorem mass (i : ℕ) (y : T.Key i) :
    ∑ z ∈ T.children i y, T.prob p (i+1) z = T.prob p i y := by
  have he : T.prior i ∘ T.key (i+1) = T.key i := funext (T.forget i)
  exact (combined (T.key (i+1)) (T.prior i) p.prob y).trans (by rw [he]; rfl)

theorem dominated {i : ℕ} {z : T.Key (i+1)} (hz : z ∈ T.keys (i+1)) :
    T.prob p (i+1) z ≤ T.prob p i (T.prior i z) := by
  rw [← T.mass p i (T.prior i z)]
  exact single_le_sum (f := T.prob p (i+1)) (s := T.children i (T.prior i z))
    (fun j _ => T.nonneg p _ j) (mem_filter.mpr ⟨hz,rfl⟩)

/-- The true conditional probability of the next symbol. The value on
a prefix of zero probability is immaterial for the path law. -/
def kernel (i : ℕ) (z : T.Key (i+1)) :=
  T.prob p (i+1) z / T.prob p i (T.prior i z)

theorem multiply {i : ℕ} {z : T.Key (i+1)} (hz : z ∈ T.keys (i+1)) :
    T.prob p i (T.prior i z) * T.kernel p i z = T.prob p (i+1) z := by
  by_cases he : T.prob p i (T.prior i z) = 0
  · rw [he, zero_mul]
    exact le_antisymm (T.nonneg p _ _) ((T.dominated p hz).trans_eq he)
  exact mul_div_cancel₀ _ he

def edge (i : ℕ) (x : Ω) := T.kernel p i (T.key (i+1) x)

theorem edge_nonneg (i : ℕ) (x : Ω) : 0 ≤ T.edge p i x :=
  div_nonneg (T.nonneg p _ _) (T.nonneg p _ _)

theorem through (i : ℕ) (x : Ω) : path (T.edge p) i x = T.prob p i (T.key i x) := by
  induction i with
  | zero => rw [T.first]; simp [path]
  | succ i ih =>
    have he := T.multiply p (T.mem (i+1) x)
    rw [T.forget] at he
    rw [path, prod_range_succ]
    exact (congrArg (· * T.edge p i x) ih).trans he

theorem law : p.prob = path (T.edge p) T.length := by
  ext x
  exact ((T.through p T.length x).trans (T.last p x)).symm

end Tree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
