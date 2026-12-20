module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! Absorb the first transverse field into the site weights. The remaining
signed field can then be tilted independently of the coefficients used
in the variance comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open Critical.Charge
open Critical.Charge.Needle (probe)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} {g : T → Transverse i j → ℝ}

theorem probe_single (z : Residual i j) (u : T) (η : T → Spin N) :
    probe (EuclideanSpace.single z 1) u η = (η u).val z.val := by
  rw [probe,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

variable [AddCommGroup T] [Fintype T]

theorem tilted_backgroundLaw_axisSum (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (v : Residual i j) (h : T → ℝ) :
    (backgroundLaw β π hg).toMeasure.tilted (axisSum v.val h) =
      (backgroundLaw β π (admissible_probeTilt hg (EuclideanSpace.single v 1) h 1)).toMeasure := by
  simpa only [probe_single,one_mul] using!
    tilted_backgroundLaw β π hg (EuclideanSpace.single v 1) h 1

theorem variance_coordinateTilt_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (v z : Residual i j)
    (h : T → ℝ) (hh : ∀ u, 0 ≤ h u) (b : T → ℝ) (s : ℝ) :
    let ρ := (backgroundLaw β π hg).toMeasure.tilted
      (fun η => axisSum v.val h η + s * axisSum z.val b η)
    variance (axisSum z.val h) ρ ≤ ∫ η, (axisSum i h η)^2 ∂ρ := by
  have hi : Integrable (fun η => Real.exp (axisSum v.val h η))
      (backgroundLaw β π hg).toMeasure :=
    (continuous_axisSum v.val h).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have H := variance_tilted_background_le hij hβ π
    (admissible_probeTilt hg (EuclideanSpace.single v 1) h 1)
    (EuclideanSpace.single z 1) (by simp [EuclideanSpace.single,PiLp.norm_single]) h hh b s
  dsimp only at H ⊢
  rw [← tilted_backgroundLaw_axisSum β π hg v h,tilted_tilted hi] at H
  simpa only [probe_single,axisSum] using! H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
