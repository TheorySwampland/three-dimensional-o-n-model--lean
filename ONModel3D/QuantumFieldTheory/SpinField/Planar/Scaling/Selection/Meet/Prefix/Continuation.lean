module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Tree

/-! Prove normalization on every continuation from the one-step
local row identities, then reduce each switch to a signed defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Tree

variable {Ω : Type} [Fintype Ω] {T : Tree Ω}
    {V : ∀ i, T.Key (i+1) → ℝ} {i : ℕ} {ε : ℝ}

/-- Normalization is tested one row at a time. -/
def Rows (T : Tree Ω) (V : ∀ i, T.Key (i+1) → ℝ) : Prop :=
  ∀ i < T.length, ∀ y ∈ T.keys i, ∑ z ∈ T.children i y, V i z = 1

def localEdge (T : Tree Ω) (V : ∀ i, T.Key (i+1) → ℝ) (i : ℕ) (x : Ω) :=
  V i (T.key (i+1) x)

def continuation (T : Tree Ω) (V : ∀ i, T.Key (i+1) → ℝ) (i : ℕ) (x : Ω) :=
  ∏ j ∈ Ico i T.length, T.localEdge V j x

theorem collect_step (hi : i < T.length) (z : T.Key (i+1)) :
    collect (T.key (i+1)) (T.continuation V i) z =
      V i z * collect (T.key (i+1)) (T.continuation V (i+1)) z := by
  rw [collect, collect, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [continuation, prod_eq_prod_Ico_succ_bot hi, localEdge, (mem_filter.mp hx).2]
  rfl

/-- Once a complete prefix has been fixed, summing all subsequent
local kernels over full records gives exactly one. -/
theorem Rows.sum (h : T.Rows V) (hi : i ≤ T.length) :
    ∀ y ∈ T.keys i, collect (T.key i) (T.continuation V i) y = 1 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    simp only [collect, sum_filter, T.final.eq_iff]
    simp [continuation]
  | of_succ i hi ih =>
    intro y hy
    have he : T.prior i ∘ T.key (i+1) = T.key i := funext (T.forget i)
    have hc := combined (T.key (i+1)) (T.prior i) (T.continuation V i) y
    rw [he] at hc
    refine hc.symm.trans ((sum_congr rfl ?_).trans (h i hi y hy))
    intro z hz
    rw [collect_step hi, ih z (mem_filter.mp hz).1, mul_one]

/-- A true local Markov comparison is a signed equation in the
unconditioned masses. The previous prefix occurs only as a weight. -/
def defect (T : Tree Ω) (p : Law Ω) (V : ∀ i, T.Key (i+1) → ℝ) (i : ℕ) (z : T.Key (i+1)) :=
  T.prob p (i+1) z - T.prob p i (T.prior i z) * V i z

theorem Rows.switch (h : T.Rows V) (p : Law Ω) (hi : i < T.length)
    (he : ∑ z ∈ T.keys (i+1), |T.defect p V i z| ≤ ε) :
    Switch univ (T.edge p) (T.localEdge V) T.length i ε := by
  refine ⟨T.Key (i+1), inferInstance, T.keys (i+1), T.key (i+1),
    fun z => |T.defect p V i z|, fun x _ => T.mem _ x, ?_, h.sum hi, he⟩
  intro x _
  change path (T.edge p) i x * |T.edge p i x - T.localEdge V i x| =
    |T.defect p V i (T.key (i+1) x)|
  rw [T.through, ← abs_of_nonneg (T.nonneg p i (T.key i x)), ← abs_mul, mul_sub,
    edge, localEdge, defect, ← T.forget i x, T.multiply p (T.mem (i+1) x)]

end Tree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
