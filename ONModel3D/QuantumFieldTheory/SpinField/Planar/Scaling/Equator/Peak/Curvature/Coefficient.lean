module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Evaluate the finite part by a primitive on the sphere. Only the
value of the strong-source remainder is needed at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

/-- Response after the exchange of the two insertion points. -/
def response (I : ℝ → ℝ) (d s : ℝ) : ℝ :=
  s ^ (3 / 2 : ℝ) * (-d * s ^ (-(d / 2)) * deriv I (s ^ (-(d / 2))))

variable {d c U : ℝ} {I : ℝ → ℝ}

theorem response_deriv (hI : ∀ T > 0, DifferentiableAt ℝ I T) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => 2 * I (x ^ (-(d / 2)))) (density (response I d) s) s := by
  have ht := hasDerivAt_rpow_const (p := -(d / 2)) (Or.inl hs.ne')
  have hh := ((hI _ (Real.rpow_pos_of_pos hs (-(d / 2)))).hasDerivAt.comp s ht).const_mul 2
  convert! hh using 1
  unfold density response
  rw [mul_right_comm, ← Real.rpow_add hs, show 3 / 2 + -(5 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, Real.rpow_sub_one hs.ne']
  ring

/-- The term growing like `T^(1/d)` contributes only a lower-end
divergence. The finite term comes entirely from the zero-source value. -/
theorem response_hasPart (hd : 0 < d) (hI : ∀ T > 0, DifferentiableAt ℝ I T)
    (hi : ∀ a > 0, IntegrableOn (density (response I d)) (Ioi a))
    (hzero : Tendsto I (𝓝[>] 0) (𝓝 (π ^ 2 / 6 * U ^ 2)))
    (htop : Tendsto (fun T : ℝ => I T - c * T ^ (1 / d)) atTop (𝓝 0)) :
    HasPart (response I d) (π ^ 4 / 3 * U ^ 2) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-(d / 2))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop (half_pos hd), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact rpow_pos_of_pos hx _
  have he (n : ℕ) : (lower n) ^ (-(d / 2)) = exp (d * n) := by
    rw [lower, ← Real.exp_mul]
    congr 1
    ring
  have hs (n : ℕ) : (exp (d * n)) ^ (1 / d) = exp n := by
    rw [← Real.exp_mul, mul_right_comm, mul_one_div_cancel hd.ne', one_mul]
  have hv (n : ℕ) : (∫ s in Ioi (lower n), density (response I d) s) =
      2 * (π ^ 2 / 6 * U ^ 2) - 2 * I (exp (d * n)) := by
    have hl : 0 < lower n := exp_pos _
    rw [← he]
    exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => response_deriv hI (hl.trans_le hx))
      (hi _ hl) ((hzero.comp hp).const_mul _)
  have ht := htop.comp (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd))
  have hlim := (tendsto_const_nhds (x := π ^ 4 / 3 * U ^ 2)).sub (ht.const_mul (2 * π ^ 2))
  rw [mul_zero, sub_zero] at hlim
  refine ⟨0, -2 * c, hlim.congr fun n => ?_⟩
  simp only [Function.comp_apply, hv, hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
