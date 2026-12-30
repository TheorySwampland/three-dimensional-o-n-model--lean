module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Annulus.Chart

/-! Conditional products of three codes that realize a space with a local net, an
algebra of multipliers and a cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open MeasureTheory
open Equator.Loop.Time
open Lower.Frame (twoSlots twoSlotsCoords twoSlots_ae)
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (Code cut cut_ae)
open Planar.Recovery.Plane.Arm.Product.Reset (Table)

/-- A conditional product realizing a space with a net M, multipliers D and a cone P. -/
structure Board {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) (X Y : Set ℂ) where
  T : Table Code Code Code
  E : Lp ℂ 2 T.law ≃ₗᵢ[ℂ] H
  cone : ∀ f, E f ∈ P ↔ f ∈ positive T.law
  cuts : ∀ s hs, E.conjStarAlgEquiv (cut T.law s hs) ∈ D
  first : ∀ s hs, E.conjStarAlgEquiv (cut T.law (sideA ⁻¹' s) (sideA_measurable hs)) ∈ (M Y).commutant
  second : ∀ s hs, E.conjStarAlgEquiv (cut T.law (sideB ⁻¹' s) (sideB_measurable hs)) ∈ (M X).commutant
  left : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  right : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  resets_left : Resets T left T.left
  resets_right : Resets T right T.right
  left_far : E.conjStarAlgEquiv left ∈ (M Y).commutant
  right_far : E.conjStarAlgEquiv right ∈ (M X).commutant

theorem sides_generate :
    (inferInstance : MeasurableSpace (Code × Code × Code)) ≤
      .comap sideA inferInstance ⊔ .comap sideB inferInstance := by
  have hA : Measurable[.comap sideA inferInstance ⊔ .comap sideB inferInstance] (sideA (C := Code) (A := Code) (B := Code)) :=
    (comap_measurable sideA).mono le_sup_left le_rfl
  have hB : Measurable[.comap sideA inferInstance ⊔ .comap sideB inferInstance] (sideB (C := Code) (A := Code) (B := Code)) :=
    (comap_measurable sideB).mono le_sup_right le_rfl
  have hi : Measurable[.comap sideA inferInstance ⊔ .comap sideB inferInstance]
      (fun z : Code × Code × Code => ((sideA z).1, (sideA z).2, (sideB z).2)) :=
    (measurable_fst.comp hA).prodMk ((measurable_snd.comp hA).prodMk (measurable_snd.comp hB))
  exact measurable_iff_comap_le.mp hi |>.trans' (MeasurableSpace.comap_id).ge

theorem slots_cut (q : Product.Chart (Fin 2) Code Code) (T : Table Code Code Code) (h₁ : T.ρ = q.base)
    (h₂ : T.μ = q.slot 0) (h₃ : T.ν = q.slot 1) (s : _root_.Set (Code × Code × Code)) (hs : MeasurableSet s) :
    (twoSlots q T h₁ h₂ h₃).conjStarAlgEquiv (cut T.law s hs) =
      cut q.law (twoSlotsCoords ⁻¹' s) (twoSlotsCoords.measurable hs) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (twoSlots q T h₁ h₂ h₃).surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  have hp := Lower.Frame.twoSlotsCoords_preserving q T h₁ h₂ h₃
  filter_upwards [twoSlots_ae q T h₁ h₂ h₃ (cut T.law s hs y), twoSlots_ae q T h₁ h₂ h₃ y,
    hp.quasiMeasurePreserving.ae_eq_comp (cut_ae T.law s hs y),
    cut_ae q.law _ (twoSlotsCoords.measurable hs) (twoSlots q T h₁ h₂ h₃ y)] with z e₁ e₂ e₃ e₄
  rw [e₁, e₄]
  change (cut T.law s hs y) (twoSlotsCoords z) = _
  change (cut T.law s hs y) (twoSlotsCoords z) = s.indicator (⇑y) (twoSlotsCoords z) at e₃
  rw [e₃]
  by_cases hz : twoSlotsCoords z ∈ s
  · rw [_root_.Set.indicator_of_mem hz, _root_.Set.indicator_of_mem (show z ∈ twoSlotsCoords ⁻¹' s from hz), e₂]
    rfl
  · rw [_root_.Set.indicator_of_notMem hz, _root_.Set.indicator_of_notMem (show z ∉ twoSlotsCoords ⁻¹' s from hz)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
