module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition

/-!
# The tangent inequality at the midpoint of a phase line

Only the inequalities at a point and its half are needed. This also
allows a quadratic cost known initially just near zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

theorem dyadic_zero :
    Tendsto (fun j : ℕ => ((2 : ℝ)^j)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
  (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2))).mono_right (nhdsGT_le_nhdsNE _)

theorem tangent {f : ℝ → ℝ} {m : ℝ} (hd : HasDerivAt f m 0)
    (hh : ∀ t, 2 * f t ≤ f (2*t) + f 0) (t : ℝ) :
    t * m ≤ f t - f 0 := by
  have he : HasDerivAt (fun u : ℝ => f (u*t)) (t*m) 0 := by
    have dg := (hasDerivAt_id' (0:ℝ)).mul_const t
    have dh : HasDerivAt f m ((0:ℝ)*t) := by rwa [zero_mul]
    simpa only [one_mul, mul_comm m, Function.comp_def] using! dh.comp 0 dg
  have hl := (hasDerivAt_iff_tendsto_slope_zero.mp he).comp dyadic_zero
  simp only [Function.comp_def, inv_inv, zero_add, zero_mul, smul_eq_mul] at hl
  refine le_of_tendsto hl (Eventually.of_forall ?_)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hk := hh (((2:ℝ)^(j+1))⁻¹ * t)
    rw [show 2 * (((2:ℝ)^(j+1))⁻¹ * t) = ((2:ℝ)^j)⁻¹ * t by rw [pow_succ]; field_simp] at hk
    rw [pow_succ] at hk
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hk]) (pow_nonneg zero_le_two j)).trans ih

theorem extend {f : ℝ → ℝ}
    (hh : ∀ t, 4 * f t ≤ f (2*t) + 3*f 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t) (t : ℝ) :
    f 0 ≤ f t := by
  have ht := (dyadic_zero.mono_right nhdsWithin_le_nhds).mul_const t
  rw [zero_mul] at ht
  obtain ⟨j, hj⟩ := (ht.eventually hs).exists
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    have hk := hh (((2:ℝ)^(j+1))⁻¹ * t)
    rw [show 2 * (((2:ℝ)^(j+1))⁻¹ * t) = ((2:ℝ)^j)⁻¹ * t by rw [pow_succ]; field_simp] at hk
    apply ih
    linarith only [hj, hk]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
