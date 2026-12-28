module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Charge

/-!
# A smooth step in the first coordinate

The step vanishes below −3 and is one above −2. Its rescaled derivative is
a nonnegative cap of integral one. Products of a step with a smooth
function are differentiated by the product rule.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {u s : ℝ} {x : Point 2}


/-- A smooth step from zero to one between −3 and −2. -/
@[expose] def rise (u : ℝ) : ℝ := Real.smoothTransition (u + 3)

theorem rise_low (h : u ≤ -3) : rise u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

theorem rise_high (h : -2 ≤ u) : rise u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

theorem rise_nonneg (u : ℝ) : 0 ≤ rise u := Real.smoothTransition.nonneg _

theorem rise_le (u : ℝ) : rise u ≤ 1 := Real.smoothTransition.le_one _

theorem rise_smooth : ContDiff ℝ (⊤ : ℕ∞) rise :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

theorem rise_deriv (u : ℝ) : HasDerivAt rise (deriv rise u) u :=
  (rise_smooth.differentiable (by simp) u).hasDerivAt

theorem deriv_rise_continuous : Continuous (deriv rise) :=
  rise_smooth.continuous_deriv (by simp)

theorem deriv_rise_nonneg (u : ℝ) : 0 ≤ deriv rise u :=
  Monotone.deriv_nonneg fun _ _ h => Real.smoothTransition.monotone (by linarith only [h])

theorem deriv_rise_low (h : u < -3) : deriv rise u = 0 := by
  have he : rise =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with w hw using rise_low (le_of_lt hw)
  rw [he.deriv_eq, deriv_const]

theorem deriv_rise_high (h : -2 < u) : deriv rise u = 0 := by
  have he : rise =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with w hw using rise_high (le_of_lt hw)
  rw [he.deriv_eq, deriv_const]

theorem deriv_rise_support : HasCompactSupport (deriv rise) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := -2)) fun u hu => by
    rcases lt_or_ge u (-3) with h | h
    · exact deriv_rise_low h
    · exact deriv_rise_high (lt_of_not_ge fun h' => hu ⟨h, h'⟩)

theorem exists_deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ u, |deriv rise u| ≤ C := by
  obtain ⟨C, hC⟩ := deriv_rise_support.exists_bound_of_continuous deriv_rise_continuous
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun u => (hC u).trans (le_max_left _ _)⟩

/-- The cap has integral one at every scale. -/
theorem integral_cap (hs : 0 < s) : ∫ u : ℝ, s⁻¹ * deriv rise (s⁻¹ * u) = 1 := by
  rw [integral_const_mul, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hs, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have h := integral_of_hasDerivAt_of_tendsto rise_deriv
    (deriv_rise_continuous.integrable_of_hasCompactSupport deriv_rise_support)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-3 : ℝ)] with w hw using (rise_low hw).symm))
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (-2 : ℝ)] with w hw using (rise_high hw).symm))
  rw [h, sub_zero]

/-- The step at scale s along the first coordinate. -/
@[expose] def ramp (s : ℝ) (x : Point 2) : ℝ := rise (s⁻¹ * x 0)

theorem ramp_smooth (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ramp s) :=
  rise_smooth.comp (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff)

theorem ramp_nonneg (s : ℝ) (x : Point 2) : 0 ≤ ramp s x := rise_nonneg _

theorem ramp_le (s : ℝ) (x : Point 2) : ramp s x ≤ 1 := rise_le _

/-- The cap at scale s along the first coordinate. -/
@[expose] def cap (s : ℝ) (x : Point 2) : ℝ := s⁻¹ * deriv rise (s⁻¹ * x 0)

theorem cap_continuous (s : ℝ) : Continuous (cap s) :=
  continuous_const.mul (deriv_rise_continuous.comp (continuous_const.mul (continuous_apply 0)))

theorem ramp_slope (s : ℝ) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (ramp s) x (Pi.single i 1) = if i = 0 then cap s x else 0 := by
  have h₁ : HasFDerivAt (fun y : Point 2 => s⁻¹ * y 0)
      (s⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul s⁻¹
  have h₂ := (rise_deriv (s⁻¹ * x 0)).comp_hasFDerivAt x h₁
  rw [show ramp s = rise ∘ fun y : Point 2 => s⁻¹ * y 0 from rfl, h₂.fderiv]
  by_cases h : i = 0
  · subst i
    simp [cap, mul_comm]
  · simp [h, Ne.symm h]

/-- The product rule along a coordinate. -/
theorem slope_mul {a b : Point 2 → ℝ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (e : Point 2) : fderiv ℝ (fun y => a y * b y) x e = fderiv ℝ a x e * b x + a x * fderiv ℝ b x e := by
  rw [fderiv_fun_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
