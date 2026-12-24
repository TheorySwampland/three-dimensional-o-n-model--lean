module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Gaussian
import Mathlib.Tactic

/-! Gaussian integrals of vectors through their amplitudes and directions,
continuity/real-wick.md, lines 51–76. The sign average in the scalar model is
an integral over all vectors, and quadratic factors only read the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function MeasureTheory FixedCenter.Large.Wick FixedCenter.Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace

section Scalar

variable {W : Type*} [Fintype W] [DecidableEq W] {J : W → W → ℝ} {d : W → ℝ}

omit [DecidableEq W] in
theorem tame_energy_mul (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {g : (W → ℝ) → ℝ}
    (hg : Tame (fun _ => 0) g) : Tame (rate J) fun ξ => g ξ * Real.exp (energy J ξ) := by
  refine ⟨hg.1.mul (continuous_energy J).rexp, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hg.2 ε hε
  refine ⟨C, hC, fun ξ => ?_⟩
  have h2 := h ξ
  simp only [zero_add] at h2
  rw [abs_mul, Real.abs_exp]
  refine (mul_le_mul h2 (Real.exp_le_exp.mpr (energy_le hJ hJ0 ξ)) (Real.exp_pos _).le
    (mul_nonneg hC (bell_pos _ ξ).le)).trans_eq ?_
  rw [bell_add]
  simp only [bell]
  ring

omit [DecidableEq W] in
theorem signed_preserving (s : W → ℤˣ) : MeasurePreserving (signed s) := by
  have h (x : W) : MeasurePreserving (fun t : ℝ => ((s x : ℤ) : ℝ) * t) := by
    rcases Int.units_eq_one_or (s x) with hx | hx
    · have e : (fun t : ℝ => ((s x : ℤ) : ℝ) * t) = id := funext fun t => by simp [hx]
      rw [e]
      exact MeasurePreserving.id _
    · have e : (fun t : ℝ => ((s x : ℤ) : ℝ) * t) = Neg.neg := funext fun t => by simp [hx]
      rw [e]
      exact Measure.measurePreserving_neg _
  exact volume_preserving_pi h

/-- The sign average is an integral over the whole space. -/
theorem expect_eq_integral (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) {g : (W → ℝ) → ℝ} (hg : Tame (fun _ => 0) g) :
    expect J d g = ∫ ξ, bell (fun y => -d y) ξ * (g ξ * Real.exp (energy J ξ)) := by
  let H (ξ : W → ℝ) := bell (fun y => -d y) ξ * (g ξ * Real.exp (energy J ξ))
  have hi : Integrable H := (tame_energy_mul hJ hJ0 hg).integrable hd
  have h1 (s : W → ℤˣ) : ∫ ξ, H (signed s ξ) = ∫ ξ, H ξ := by
    have hp := signed_preserving s
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.1)).symm
  have h2 (s : W → ℤˣ) : Integrable fun ξ => H (signed s ξ) :=
    (signed_preserving s).integrable_comp_of_integrable hi
  have e (ξ : W → ℝ) : bell (fun y => -d y) ξ * (square (id : W → W) ∅ ξ *
      FixedCenter.Large.Wick.average J g ξ) = (∑ s, H (signed s ξ)) / 2 ^ Fintype.card W := by
    simp only [H, bell_signed, square, prod_empty, one_mul, FixedCenter.Large.Wick.average]
    rw [← mul_sum, mul_div_assoc]
  rw [FixedCenter.Large.Wick.expect, moment]
  simp only [e]
  rw [integral_div, integral_finsetSum _ fun s _ => h2 s, sum_congr rfl fun s _ => h1 s, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_units_int]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

end Scalar

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {d : V → ℝ}
  {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {ι : Type*}

/-- The vectors with given coordinates. -/
def gather (ξ : V × Fin N → ℝ) (x : V) : SpinSpace N := WithLp.toLp 2 fun k => ξ (x, k)

omit [Fintype V] [DecidableEq V] in
theorem gather_flatten (y : V → SpinSpace N) : gather (flatten y) = y := rfl

omit [Fintype V] [DecidableEq V] in
theorem continuous_gather : Continuous (gather (V := V) (N := N)) :=
  continuous_pi fun x => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => continuous_apply (x, k))

omit [Fintype V] [DecidableEq V] in
theorem tensor_comm (hJ : ∀ x y, J x y = J y x) (p q : V × Fin N) :
    tensor (Fin N) J p q = tensor (Fin N) J q p := by
  simp only [tensor, hJ p.1, eq_comm (a := p.2)]

omit [Fintype V] [DecidableEq V] in
theorem tensor_nonneg (hJ0 : ∀ x y, 0 ≤ J x y) (p q : V × Fin N) : 0 ≤ tensor (Fin N) J p q := by
  unfold tensor
  split_ifs
  exacts [hJ0 _ _, le_rfl]

omit [DecidableEq V] in
theorem energy_flatten (y : V → SpinSpace N) : energy (tensor (Fin N) J) (flatten y) +
    linear (flatten h) (flatten y) = action J h y := by
  have h1 : energy (tensor (Fin N) J) (flatten y) = (∑ x, ∑ z, J x z * ⟪y x, y z⟫_ℝ) / 2 := by
    rw [energy, Fintype.sum_prod_type]
    refine congrArg (· / 2) (sum_congr rfl fun x _ => ?_)
    have e (k : Fin N) : ∑ q, tensor (Fin N) J (x, k) q * (flatten y (x, k) * flatten y q) =
        ∑ z, J x z * (y x k * y z k) := sum_tensor J (x, k) fun q => flatten y (x, k) * flatten y q
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, PiLp.inner_apply]
    exact congrArg _ (sum_congr rfl fun k _ => mul_comm _ _)
  have h2 : linear (flatten h) (flatten y) = ∑ x, ⟪h x, y x⟫_ℝ := by
    rw [linear, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, h2, action]

omit [DecidableEq V] in
theorem bell_flatten (r : V → ℝ) (σ : V → Spin N) :
    bell (fun p : V × Fin N => -d p.1) (flatten (joined (r, σ))) = bell (fun x => -d x) r := by
  rw [bell, bell, Fintype.sum_prod_type]
  refine congrArg Real.exp (sum_congr rfl fun x _ => ?_)
  have h1 : ∑ k, (joined (r, σ) x k) ^ 2 = r x ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_joined, sq_abs]
  rw [← h1, mul_sum, sum_div]
  rfl

/-- Quadratic factors at the sites `x a` read the amplitudes. -/
theorem expect_shell (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) (x : ι → V) (T : Finset ι)
    (hg : Tame (fun _ => 0) fun ξ : V × Fin N → ℝ => (∏ a ∈ T, ∑ k, ξ (x a, k) ^ 2) *
      f (gather ξ) * Real.exp (linear (flatten h) ξ)) :
    expect (tensor (Fin N) J) (fun p => d p.1) (fun ξ : V × Fin N → ℝ =>
      (∏ a ∈ T, ∑ k, ξ (x a, k) ^ 2) * f (gather ξ) * Real.exp (linear (flatten h) ξ)) =
        (area N / 2) ^ Fintype.card V * moment d x T (shell J h f) := by
  have hr : ∀ p : V × Fin N, rate (tensor (Fin N) J) p < d p.1 := fun p => by
    rw [rate_tensor]
    exact hd p.1
  have ht := tame_energy_mul (tensor_comm hJ) (tensor_nonneg hJ0) hg
  rw [expect_eq_integral (tensor_comm hJ) (tensor_nonneg hJ0) hr hg]
  have hi := ht.integrable hr
  have hp := flatten_preserving (V := V) (N := N)
  have hj := integral_joined (hp.integrable_comp_of_integrable hi)
  simp only [Function.comp_apply] at hj
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.1), hj,
    moment]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun r => ?_))
  have e (σ : V → Spin N) : (∏ a ∈ T, ∑ k, flatten (joined (r, σ)) (x a, k) ^ 2) = square x T r := by
    refine prod_congr rfl fun a _ => ?_
    change ∑ k, (joined (r, σ) (x a) k) ^ 2 = _
    rw [← EuclideanSpace.real_norm_sq_eq, norm_joined, sq_abs]
  have e1 (σ : V → Spin N) : bell (fun p : V × Fin N => -d p.1) (flatten (joined (r, σ))) *
      ((∏ a ∈ T, ∑ k, flatten (joined (r, σ)) (x a, k) ^ 2) * f (gather (flatten (joined (r, σ)))) *
        Real.exp (linear (flatten h) (flatten (joined (r, σ)))) *
          Real.exp (energy (tensor (Fin N) J) (flatten (joined (r, σ))))) =
      bell (fun y => -d y) r * square x T r *
        (f (joined (r, σ)) * Real.exp (action J h (joined (r, σ)))) := by
    rw [e, bell_flatten, gather_flatten, ← energy_flatten, Real.exp_add]
    ring
  simp only [e1]
  rw [integral_const_mul, shell, total, radius]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
