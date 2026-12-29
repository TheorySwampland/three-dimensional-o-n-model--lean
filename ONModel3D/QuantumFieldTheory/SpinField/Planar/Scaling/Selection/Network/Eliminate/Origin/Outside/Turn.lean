module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
import Mathlib.Tactic.FinCases

/-! The zero-time prediction of a turned exterior reading is the
purified plane reading in the turned coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics NonGaussian
open CenterPlane (observed)
open Stiffness.Markov (level reindex)
open Thermal.Exclusion
open Detection.Positive Detection.Mixing
open Detection.Positive.Cross.Plane (embed)

theorem turn_recenter (h : ℕ) (X : Wall.Observable) :
    (⇑X ∘ reindex (turn h)) = ⇑(Purify.recenter h X) ∘ reindex (turn 0) := by
  funext σ
  change X (reindex (turn h) σ) = X (reindex (Transfer.move h).symm (reindex (turn 0) σ))
  apply congrArg X
  funext y
  change σ (turn h y) = σ (turn 0 ((Transfer.move h).symm y))
  apply congrArg σ
  funext i
  fin_cases i <;> simp [turn_apply,Transfer.move,sub_eq_add_neg]
  omega

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem turn_prediction (hν : IsFreeBoundaryState betaChi ν) (h : ℕ) (X : Wall.Observable) :
    ν.toMeasure[⇑X ∘ reindex (turn h) | Recovery.Plane.face] =ᵐ[ν.toMeasure]
      ⇑(embed (Purify.read h X)) ∘ reindex (turn 0) := by
  rw [turn_recenter]
  have hν₀ := free_unique hν NonGaussian.Threshold.free_at_chi
  have hi : Integrable (⇑(Purify.recenter h X)) ν.toMeasure := by
    rw [hν₀]
    exact Wall.integrable _
  have hread : ⇑(embed (Purify.read h X)) =ᵐ[ν.toMeasure]
      ν.toMeasure[⇑(Purify.recenter h X) | observed 2 (level 2 0)] := by
    rw [hν₀]
    exact Purify.read_ae h X
  have he : (⇑(embed (Purify.read h X)) ∘ reindex (turn 0)) =ᵐ[ν.toMeasure]
      (ν.toMeasure[⇑(Purify.recenter h X) | observed 2 (level 2 0)]) ∘ reindex (turn 0) :=
    (turn_preserving hν 0).quasiMeasurePreserving.ae hread
  exact (turn_condExp hν 0 hi).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
