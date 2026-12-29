module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure

/-! An exterior preparation represents the same actual vector on the
reindexed lattice face as the original free-wall input. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed
open Stress.Fixed.Gap.Report (holeWeight holeWeight_continuous)
open Stiffness.Markov (reindex)
open Equator.Loop.Time.Light.Plane (Whole)
open Outside (turn turn_level turn_preserving turn_condExp)

local notation "Ω" => SpinConfiguration 2

/-- A bounded deleted preparation and the original test give the same
conditional mean on the reindexed face, with the original mirror norm. -/
theorem of_preparation {ν : ProbabilityMeasure Ω} {r h s : ℕ} {F : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ h) (hs : s < h)
    (X : Wall.Test r) (hF : IsBoundedObservable F)
    (hpair : ∀ H : Observable, IsBoundedObservable H → DependsOn H (box s : Set Site)ᶜ →
      (∫ σ, X.val σ * H σ ∂ν.toMeasure) =
        ∫ σ, Deletion.normalized ν s σ * F σ * H σ ∂ν.toMeasure) :
    ∃ v : Whole ν, ‖v‖ = Shell.mirror ν X.val h ∧
      (⇑v.val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[X.val ∘ reindex (turn h) | Recovery.Plane.face] σ : ℂ)) ∧
      (⇑v.val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[(Deletion.normalized ν s * F) ∘ reindex (turn h) | Recovery.Plane.face] σ : ℂ)) := by
  have hm := turn_preserving hν h
  obtain ⟨v, hv, hv'⟩ := vector hν hr X.property.1 X.property.2 (turn h) hm (turn_level h)
  have hN : IsBoundedObservable (Deletion.normalized ν s) := by
    have hb : IsBoundedObservable (holeWeight (box (s / 2))) := .of_continuous (holeWeight_continuous _)
    have he : Deletion.normalized ν s =
        (∫ σ, holeWeight (box (s / 2)) σ ∂ν.toMeasure)⁻¹ • holeWeight (box (s / 2)) := by
      funext σ
      exact div_eq_inv_mul _ _
    rw [he]
    exact hb.smul _
  have hG : IsBoundedObservable (Deletion.normalized ν s * F) := hN.mul hF
  have hax := axis_prediction_eq hs X.property.1 hG hpair
  have hX := turn_condExp hν h (X.property.1.integrable ν)
  have hY := turn_condExp hν h (hG.integrable ν)
  have he := hX.trans ((hm.quasiMeasurePreserving.ae_eq_comp hax).trans hY.symm)
  exact ⟨v, hv, hv', hv'.trans (he.mono fun σ hσ => congrArg Complex.ofReal hσ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
