module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Soup
public import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Sum

/-! A gas of letters of two kinds is the superposition of the two gases. The
operators of single letters commute, so the binomial theorem applies -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open Finset

variable {L A : Type*} [AddCommMonoid A]

/-- Adding one letter as an additive operator. -/
def stepHom (μ : L → A) (ρ : L → ℝ≥0∞) : AddMonoid.End (A → ℝ≥0∞) where
  toFun := step μ ρ
  map_zero' := by
    funext m
    simp [step]
  map_add' := step_add

variable {μ : L → A} {ρ σ : L → ℝ≥0∞} {F : A → ℝ≥0∞} {m : A}

theorem stepHom_pow (n : ℕ) (F : A → ℝ≥0∞) : (stepHom μ ρ ^ n) F = (step μ ρ)^[n] F := by
  rw [AddMonoid.End.coe_pow]
  rfl

omit [AddCommMonoid A] in
theorem end_sum_apply {ι : Type*} (s : Finset ι) (T : ι → AddMonoid.End (A → ℝ≥0∞)) :
    (∑ i ∈ s, T i) F m = ∑ i ∈ s, T i F m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    rfl

theorem step_iterate_split (n : ℕ) :
    (step μ (ρ + σ))^[n] F m = ∑ p ∈ antidiagonal n,
      (n.choose p.1 : ℝ≥0∞) * (step μ ρ)^[p.1] ((step μ σ)^[p.2] F) m := by
  have ha : stepHom μ (ρ + σ) = stepHom μ ρ + stepHom μ σ :=
    AddMonoidHom.ext fun F => step_weight_add
  have hc : Commute (stepHom μ ρ) (stepHom μ σ) := AddMonoidHom.ext fun F => step_comm
  have h := congrArg (fun T : AddMonoid.End (A → ℝ≥0∞) => T F m) (hc.add_pow' n)
  rw [← stepHom_pow, ha]
  refine h.trans ?_
  rw [end_sum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [← stepHom_pow, ← stepHom_pow, ← nsmul_eq_mul]
  rfl

theorem factorial_choose {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    (n.factorial : ℝ≥0∞)⁻¹ * (n.choose p.1 : ℝ≥0∞) =
      (p.1.factorial : ℝ≥0∞)⁻¹ * (p.2.factorial : ℝ≥0∞)⁻¹ := by
  have h : (n.choose p.1 * p.1.factorial * p.2.factorial : ℕ) = n.factorial := by
    rw [← mem_antidiagonal.mp hp]
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have h0 (k : ℕ) : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h1 (k : ℕ) : (k.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hc : (n.choose p.1 : ℝ≥0∞) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr fun hc => n.factorial_ne_zero ?_
    rw [← h, hc, zero_mul, zero_mul]
  rw [← h]
  push_cast
  rw [ENNReal.mul_inv (.inr (h1 _)) (.inr (h0 _)),
    ENNReal.mul_inv (.inr (h1 _)) (.inr (h0 _)), mul_comm, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]

/-- Two independent gases superpose. -/
theorem soup_weight_add :
    soup μ (ρ + σ) F m = soup μ ρ (soup μ σ F) m := by
  let X (p : ℕ × ℕ) : ℝ≥0∞ := (p.1.factorial : ℝ≥0∞)⁻¹ * (p.2.factorial : ℝ≥0∞)⁻¹ *
    (step μ ρ)^[p.1] ((step μ σ)^[p.2] F) m
  have h1 : soup μ (ρ + σ) F m = ∑' n, ∑ p ∈ antidiagonal n, X p := by
    refine tsum_congr fun n => ?_
    rw [step_iterate_split, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← mul_assoc, factorial_choose hp]
  have h2 : soup μ ρ (soup μ σ F) m = ∑' i, ∑' j, X (i, j) := by
    refine tsum_congr fun i => ?_
    have hs : soup μ σ F = fun m => ∑' j : ℕ, (j.factorial : ℝ≥0∞)⁻¹ * (step μ σ)^[j] F m := rfl
    rw [hs, step_iterate_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [step_iterate_const_mul, ← mul_assoc]
  rw [h1, h2, ← tsum_prod (f := fun i j => X (i, j)),
    ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
