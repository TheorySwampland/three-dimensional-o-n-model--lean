module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Loss
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Input
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.Linarith

/-! For the free XY state the cumulant of the window controls the normalized gap
of the box, so (5) of xy/endpoint.md holds with that gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter MeasureTheory Flat
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem gap_le_quartic (hν : IsFreeBoundaryState β ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) :
    Charge.gap ν (2 ^ j) ≤ 4 / 3 * quartic hg j := by
  have hF := isLatticeField (N := 2) (varianceUnit ν hg)
  have h₁ := Mesh.boxRatio_le hν (R := 2 ^ j) (by positivity)
  have h₂ := Mesh.boxDeficit_le_plateau hν (Mesh.normalized_of_lattice hF) (mesh_le_one j)
    (meshRadius_mesh j)
  have he : fourthCumulant (ν.map (latticeField (varianceUnit ν hg) (mesh j)))
      (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => plateau) = -quartic hg j := by
    rw [fourthCumulant_repeat, quartic, reading]
    change (∫ ω : QuantumFieldTheory.SpinField.Field 2, (ω (componentTest 0 plateau)) ^ 4 ∂_) -
      3 * (∫ ω : QuantumFieldTheory.SpinField.Field 2, (ω (componentTest 0 plateau)) ^ 2 ∂_) ^ 2 = _
    rw [hF.power_integral, hF.power_integral]
    ring
  rw [he, neg_neg] at h₂
  rw [Charge.gap_eq hν]
  linarith only [h₁, h₂]

theorem exists_loss (hν : IsFreeBoundaryState β ν) :
    ∃ D : ℕ → ℝ, IsLoss (dyadicLog (boxSum ν)) D (fun j => Charge.gap ν (2 ^ j)) := by
  have hi := Mesh.input_of_free hν
  have h₀ := magnetization_free hν
  have hX := NonGaussian.Threshold.boxSum_tendsto hν
  refine ⟨_, loss_close hi h₀ hX, fun _ hε => drift hi h₀ hX hε, fun ζ hζ => ?_⟩
  obtain ⟨r, hr, hr'⟩ := gain hi h₀ hX (show 0 < 3 / 4 * ζ by positivity)
  refine ⟨r, hr, hr'.mono fun j hj hz => hj ?_⟩
  linarith only [gap_le_quartic hν hi.positive.twoPoint_nonneg j, hz]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
