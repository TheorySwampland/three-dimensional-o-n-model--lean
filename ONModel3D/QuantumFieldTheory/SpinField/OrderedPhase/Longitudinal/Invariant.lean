module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Background
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PlaneTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! Rotations preserving the single-site factors of a weighted torus law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge
open Critical.Activation (multiplier projected)

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T]
  {g : T → Transverse i j → ℝ}

theorem integral_backgroundLaw_ratio (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (F : (T → Spin N) → ℝ) :
    (∫ η, F η ∂(backgroundLaw β π hg).toMeasure) =
      (∫ η, F η * multiplier g η ∂(torusLaw N β π).toMeasure) /
        (∫ η, multiplier g η ∂(torusLaw N β π).toMeasure) := by
  rw [integral_backgroundLaw, integral_torusLaw, integral_torusLaw,
    div_div_div_cancel_right₀ (torusPartition_pos N β π).ne']
  have hw (η : T → Spin N) :
      chargeWeight β π i j g η = multiplier g η * torusWeight β π η := by
    rw [mul_comm]
    rfl
  simp only [chargeMean, chargePartition, hw, mul_assoc]

theorem integral_backgroundLaw_rotate (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hinv : ∀ u s, g u (spinProj i j (rotateSpin U s)).val = g u (spinProj i j s).val)
    (F : (T → Spin N) → ℝ) :
    (∫ η, F (fun x => rotateSpin U (η x)) ∂(backgroundLaw β π hg).toMeasure) =
      ∫ η, F η ∂(backgroundLaw β π hg).toMeasure := by
  have hw (η : T → Spin N) :
      multiplier g (fun x => rotateSpin U (η x)) = multiplier g η := by
    simp only [multiplier, projected, hinv]
  have he := integral_torusLaw_rotate β π U (fun η => F η * multiplier g η)
  simp only [hw] at he
  rw [integral_backgroundLaw_ratio, integral_backgroundLaw_ratio, he]

/-- Site weights depending on one residual coordinate are unaffected by
rotations of two other axes. The observable needs no regularity assumption. -/
theorem integral_backgroundLaw_planeTurn (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (μ : Residual i j) (hμ : ∀ u (x y : Transverse i j), x μ = y μ → g u x = g u y)
    {k l : Fin N} (hk : μ.val ≠ k) (hl : μ.val ≠ l) (t : ℝ) (F : (T → Spin N) → ℝ) :
    (∫ η, F (planeTurn k l t η) ∂(backgroundLaw β π hg).toMeasure) =
      ∫ η, F η ∂(backgroundLaw β π hg).toMeasure := by
  refine integral_backgroundLaw_rotate β π hg ((Critical.Cut.generator k l).rotation t) ?_ F
  intro u s
  apply hμ
  rw [spinProj_apply, spinProj_apply]
  exact planeTurn_other hk hl t (fun _ : T => s) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
