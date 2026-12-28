module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode

/-! For a bounded odd vector the zero mode cancels exactly. If the
first response vanishes too, the mean absolute prediction costs at
most eighteen times the ratio of the second to first harmonics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed
open NonGaussian (betaChi)
open Equator.Window.Ramp.Budget.Trial.Relay
open Recovery.Layer.Match

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {A D : Finset Site}
    {X : Fin 2 → Observable} {B : ℝ}

theorem identify (a : FreeReference ν μ D) (ha : A ⊆ D) (hx : VectorTest A X)
    (hz : response betaChi D X = 0) (i : Fin 2) (σ : SpinConfiguration 2) :
    (∫ y, inside A (X i) y * difference μ D A σ y ∂base μ A) = wall betaChi D (X i) σ := by
  have hu := (a.inside _ ha).window
  have hi := a.invariant _ ha
  have hf := hx.continuous i
  have hs := hx.support i
  have hh {g : Pattern 2 A → ℝ} (h : Continuous g) :
      Integrable (fun y => inside A (X i) y * g y) (base μ A) :=
    ((continuous_inside _ hf).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := hh (continuous_channel betaChi μ D A σ)
  have h₂ := hh (continuous_curry σ (Angle.joint_signAverage betaChi μ D A))
  have h₃ := hh (continuous_model betaChi μ D A (signal betaChi μ D A σ))
  have h₄ := (continuous_inside _ hf).integrable_of_hasCompactSupport
    (μ := base μ A) (.of_compactSpace _)
  simp only [difference, mul_sub, mul_one]
  erw [integral_sub (h₁.sub h₂) (h₃.sub h₄), integral_sub h₁ h₂, integral_sub h₃ h₄,
    wall_eq hu ha hf hs, sign_zero a ha hx, linear_eq hu ha hf hs, integral_inside μ hf hs,
    hx.toColors.linear hu hi _ hx.continuous hx.support, hx.centered hu hi i hf hs]
  change _ - 0 - (response betaChi D X * _ - 0) = _
  rw [hz, zero_mul, sub_zero, sub_zero, sub_zero]

theorem point_bound (a : FreeReference ν μ D) (ha : A ⊆ D)
    (ht : 0 < harmonic betaChi μ D A 1) (hs : harmonic betaChi μ D A 1 ≤ 1/8)
    (hx : VectorTest A X) (hz : response betaChi D X = 0)
    (i : Fin 2) (hB : 0 ≤ B) (hb : ∀ σ, |X i σ| ≤ B) (σ : SpinConfiguration 2) :
    harmonic betaChi μ D A 1 * |wall betaChi D (X i) σ| ≤ B * budget μ D A σ := by
  rw [← identify a ha hx hz, ← abs_of_pos ht, ← abs_mul, ← integral_const_mul,
    ← cost_integral a ha σ, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (((continuous_cost μ D A σ).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul B)
    (.of_forall fun y => ?_)
  dsimp only
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (hb _) (point a ha ht hs σ y) (abs_nonneg _) hB

theorem mean_bound (a : FreeReference ν μ D) (ha : A ⊆ D)
    (ht : 0 < harmonic betaChi μ D A 1) (hs : harmonic betaChi μ D A 1 ≤ 1/8)
    (hx : VectorTest A X) (hz : response betaChi D X = 0)
    (i : Fin 2) (hB : 0 ≤ B) (hb : ∀ σ, |X i σ| ≤ B) :
    (∫ σ, |wall betaChi D (X i) σ| ∂μ.toMeasure) ≤
      B * (18 * harmonic betaChi μ D A 2 / harmonic betaChi μ D A 1) := by
  rw [← mul_div_assoc, le_div_iff₀ ht, mul_comm, ← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_integral a ha ht hs) hB)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg ht.le (abs_nonneg _))
    (((continuous_budget μ D A).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul B)
    (.of_forall (point_bound a ha ht hs hx hz i hB hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode
end
