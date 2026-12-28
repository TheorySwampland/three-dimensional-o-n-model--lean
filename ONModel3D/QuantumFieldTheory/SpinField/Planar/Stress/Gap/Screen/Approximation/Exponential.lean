module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Window

/-! # Gaussian moment control of the full lattice report -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

theorem coordinate (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) (i : Fin m) :
    (∫ σ, Real.exp (Signal.rate (27*C^2) * (W.signal σ i)^2) ∂ν.toMeasure) ≤ 2 := by
  have hr' : 1 ≤ ((3*r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3*r by omega)
  refine (Signal.integral_exp_sq_of_box (s := box (3*r)) (x₀ := 0)
    (w := W.weight i) hν hr' hC (fun x hx => ?_) (fun x _ => ?_) (W.color i)).1
  · simpa only [sub_zero, Nat.floor_natCast] using hx
  · simpa only [Displacement.Fold.scale, Nat.floor_natCast, div_eq_mul_inv] using W.bound i x

theorem exponential (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) :
    (∫ σ, Real.exp (Signal.rate (27*C^2) * ‖W.signal σ‖^2) ∂ν.toMeasure) ≤ 1 + (m:ℝ)*2 := by
  let a := Signal.rate (27*C^2)
  let F (i : Fin m) (σ : SpinConfiguration 2) := Real.exp (a * (W.signal σ i)^2)
  have hi (i : Fin m) : Integrable (F i) ν.toMeasure :=
    (continuous_const.mul (((continuous_apply i).comp W.continuous).pow 2)).rexp
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => Real.exp (a * ‖W.signal σ‖^2)) ν.toMeasure :=
    (continuous_const.mul (W.continuous.norm.pow 2)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hs : Integrable (fun σ => ∑ i, F i σ) ν.toMeasure :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine (integral_mono hj ((integrable_const 1).add hs) (fun σ =>
    Window.exp_norm (W.signal σ) (Signal.rate_pos _).le)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hs, integral_finsetSum _ (fun i _ => hi i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => coordinate W hν hC hr i)
  simpa [F, a] using add_le_add_right hh (1 : ℝ)

theorem weighted_square (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) {X : Observable} (hX : IsBoundedObservable X)
    {δ : ℝ} (h : ∀ σ,
      |X σ| ≤ δ / (1 + (m:ℝ)*2) * Real.exp (Signal.rate (27*C^2)/2 * ‖W.signal σ‖^2)) :
    (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ δ^2 := by
  let b := 1 + (m:ℝ)*2
  let a := Signal.rate (27*C^2)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hi : Integrable (fun σ => Real.exp (a * ‖W.signal σ‖^2)) ν.toMeasure :=
    (continuous_const.mul (W.continuous.norm.pow 2)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hh (σ : SpinConfiguration 2) :
      |X σ|^2 ≤ (δ/b)^2 * Real.exp (a * ‖W.signal σ‖^2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (h σ) 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    dsimp only [a, b]
    congr 2
    norm_num
    ring
  refine (integral_mono ((Displacement.Odd.bounded_pow hX 2).integrable ν)
    (hi.const_mul ((δ/b)^2)) hh).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (exponential W hν hC hr) (sq_nonneg (δ / b))).trans ?_
  change (δ / b)^2 * b ≤ δ^2
  calc
    _ = δ^2 / b := by field_simp
    _ ≤ _ := div_le_self (sq_nonneg _) hb

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
