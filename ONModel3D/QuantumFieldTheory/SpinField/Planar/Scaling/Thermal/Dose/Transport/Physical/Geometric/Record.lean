module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Capture
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! Operators of the plane record that commute with all its bounded multipliers commute
with each other. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open MeasureTheory
open Planar.Recovery.Plane (space planeSpace)
open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply mul mul_ae)
open Planar.Recovery.Plane.Arm.Product (cut cut_ae)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)

variable (μ : FieldLaw 2)

private theorem indicator_measurable {s : Set (Field 2)} (hs : MeasurableSet[zeroRecord] s) :
    Measurable[zeroRecord] (s.indicator (fun _ => (1:ℝ))) := by
  have h : Measurable[zeroRecord] fun _ : Field 2 => (1:ℝ) := measurable_const
  exact h.indicator hs

private theorem indicator_unit (s : Set (Field 2)) (ω : Field 2) : |s.indicator (fun _ => (1:ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ s <;> simp [h]

/-- The plane vectors as square integrable functions of the plane record. -/
private noncomputable def face :
    space μ ≃ₗᵢ[ℂ] @Lp (Field 2) ℂ zeroRecord _ 2 (μ.toMeasure.trim zeroRecord_le) :=
  lpMeasToLpTrimLie ℂ ℂ 2 μ.toMeasure zeroRecord_le

private theorem face_ae (x : space μ) : ⇑(face μ x) =ᵐ[μ.toMeasure] ⇑x.val :=
  lpMeasToLpTrim_ae_eq zeroRecord_le x

private theorem face_cut {s : Set (Field 2)} (hs : MeasurableSet[zeroRecord] s) (x : space μ) :
    face μ (multiplier μ _ (indicator_measurable hs) (indicator_unit s) x) =
      @cut _ zeroRecord (μ.toMeasure.trim zeroRecord_le) s hs (face μ x) := by
  refine @Lp.ext _ _ zeroRecord _ _ _ _ _ ?_
  refine (StronglyMeasurable.ae_eq_trim_iff zeroRecord_le (@Lp.stronglyMeasurable _ _ zeroRecord _ _ _ _)
    (@Lp.stronglyMeasurable _ _ zeroRecord _ _ _ _)).mpr ?_
  have h₁ := ae_eq_of_ae_eq_trim (@cut_ae _ zeroRecord (μ.toMeasure.trim zeroRecord_le) s hs (face μ x))
  have h₂ := face_ae μ (multiplier μ _ (indicator_measurable hs) (indicator_unit s) x)
  rw [multiplier_apply] at h₂
  filter_upwards [h₁, h₂, mul_ae μ.toMeasure _ ((indicator_measurable hs).mono zeroRecord_le le_rfl)
    (indicator_unit s) x.val, face_ae μ x] with ω e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃]
  by_cases h : ω ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, e₄, Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Complex.ofReal_zero, zero_mul]

variable {μ}

theorem record_commute {S T : space μ →L[ℂ] space μ}
    (hS : ∀ F hF hb, Commute S (multiplier μ F hF hb)) (hT : ∀ F hF hb, Commute T (multiplier μ F hF hb)) :
    Commute S T := by
  have key {R : space μ →L[ℂ] space μ} (hR : ∀ F hF hb, Commute R (multiplier μ F hF hb)) (s)
      (hs : MeasurableSet[zeroRecord] s) :
      Commute ((face μ).conjStarAlgEquiv R) (@cut _ zeroRecord (μ.toMeasure.trim zeroRecord_le) s hs) := by
    have h₁ : @cut _ zeroRecord (μ.toMeasure.trim zeroRecord_le) s hs =
        (face μ).conjStarAlgEquiv (multiplier μ _ (indicator_measurable hs) (indicator_unit s)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, face_cut, LinearIsometryEquiv.apply_symm_apply]
    rw [h₁]
    exact (hR _ (indicator_measurable hs) (indicator_unit s)).map (face μ).conjStarAlgEquiv
  have h := @commute_of_cuts _ zeroRecord (μ.toMeasure.trim zeroRecord_le) (isFiniteMeasure_trim zeroRecord_le) _ _
    (key hS) (key hT)
  have h₂ := h.map (face μ).conjStarAlgEquiv.symm
  rwa [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
