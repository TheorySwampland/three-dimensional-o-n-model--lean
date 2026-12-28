module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Pointwise
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! Marginal and postprocessing estimates for the same signed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

/-- Forgetting part of a record, or using a common private randomizer,
on two true laws and one signed polynomial. -/
def Observation (P T : Pair) (Z : P.Ω → ℝ) (W : T.Ω → ℝ) : Prop :=
  ∃ K : P.Ω → T.Ω → ℝ,
    (∀ x ∈ P.atoms, ∀ y ∈ T.atoms, 0 ≤ K x y) ∧
    (∀ x ∈ P.atoms, ∑ y ∈ T.atoms, K x y ≤ 1) ∧
    ∀ y ∈ T.atoms,
      T.p y = ∑ x ∈ P.atoms, P.p x * K x y ∧
      T.q y = ∑ x ∈ P.atoms, P.q x * K x y ∧
      T.q y * W y = ∑ x ∈ P.atoms, P.q x * Z x * K x y

variable {P T : Pair} {Z : P.Ω → ℝ} {W : T.Ω → ℝ}

theorem Observation.contract (h : Observation P T Z W) :
    variation T.atoms T.p (fun y => T.q y * W y) ≤
      variation P.atoms P.p (fun x => P.q x * Z x) := by
  obtain ⟨K, hk, hm, he⟩ := h
  refine le_trans (le_of_eq ?_) (postprocess _ _ K _ _ hk hm)
  unfold variation
  exact sum_congr rfl fun y hy => by simp only [(he y hy).1, (he y hy).2.2]

private theorem conditional_moment {Ω : Type*} {S : Finset Ω} {p z : Ω → ℝ} {m w : ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x) (hm : m = ∑ x ∈ S, p x)
    (hz : m * w = ∑ x ∈ S, p x * z x) (a : ℝ) (d : ℕ) :
    m * |(w - 1)/a| ^ d ≤ ∑ x ∈ S, p x * |(z x - 1)/a| ^ d := by
  have hn : 0 ≤ m := hm.symm ▸ sum_nonneg hp
  rcases hn.eq_or_lt with he | he
  · rw [← he, zero_mul]
    exact sum_nonneg fun x hx => mul_nonneg (hp x hx) (pow_nonneg (abs_nonneg _) _)
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ => ‖u‖ ^ d) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) d
  have hj := hconv.map_centerMass_le (p := fun x => (z x - 1)/a) hp
    (hm ▸ he) (fun _ _ => Set.mem_univ _)
  simp only [centerMass, Function.comp_apply, smul_eq_mul, Real.norm_eq_abs, ← hm] at hj

  have hi : (∑ x ∈ S, p x * ((z x - 1)/a)) = m * ((w-1)/a) := by
    simp only [← mul_assoc, mul_sub, mul_one, div_eq_mul_inv, ← sum_mul,
      sum_sub_distrib, ← hz, ← hm]
  rw [hi, inv_mul_cancel_left₀ he.ne'] at hj
  exact (mul_le_mul_of_nonneg_left hj he.le).trans_eq (mul_inv_cancel_left₀ he.ne' _)

/-- Jensen for the positive-degree density difference passes to the
same observation. No moment is taken in the other law. -/
theorem Observation.moment (h : Observation P T Z W) (a : ℝ) (d : ℕ) :
    ∑ y ∈ T.atoms, T.q y * |(W y - 1)/a| ^ d ≤
      ∑ x ∈ P.atoms, P.q x * |(Z x - 1)/a| ^ d := by
  obtain ⟨K, hk, hm, he⟩ := h
  calc
    _ ≤ ∑ y ∈ T.atoms, ∑ x ∈ P.atoms, P.q x * K x y * |(Z x - 1)/a| ^ d := by
      refine sum_le_sum fun y hy => ?_
      refine conditional_moment (p := fun x => P.q x * K x y)
        (fun x hx => mul_nonneg (P.right x hx) (hk x hx y hy)) (he y hy).2.1 ?_ a d
      exact (he y hy).2.2.trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      simp only [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (P.right x hx)
        (hm x hx)) (pow_nonneg (abs_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
