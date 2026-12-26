module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp

/-! A rectangular box as the image of a cube of independent uniform shares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set
open scoped unitInterval

variable {ι : Type} [Fintype ι] {d : ι → ℝ}
local notation "E" => (ι → ℝ)

theorem volume_box (hd : ∀ i, 0 < d i) :
    (volume : Measure E).restrict (Icc 0 d) =
      ENNReal.ofReal (∏ i, d i) •
        (volume : Measure (ι → I)).map (fun q i => d i * (q i).val) := by
  classical
  let F : E → E := fun x i => d i * x i
  let U : (ι → I) → E := fun q i => (q i).val
  have hF : Measurable F := by unfold F; fun_prop
  have hU : MeasurePreserving U volume (volume.restrict (Icc 0 1)) := by
    rw [← pi_univ_Icc, volume_pi, volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi (fun _ => volume) _
      (f := fun _ => Subtype.val) fun _ => unitInterval.measurePreserving_subtypeVal
  have he : F ⁻¹' Icc 0 d = Icc 0 1 := by
    ext x
    exact and_congr
      (forall_congr' fun i => (mul_nonneg_iff_of_pos_left (hd i)))
      (forall_congr' fun i => mul_le_iff_le_one_right (hd i))
  have hd' : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
  have hs : ENNReal.ofReal (∏ i, d i) • (volume.map F) = volume := by
    have hm := Real.smul_map_diagonal_volume_pi (D := d)
      (by rw [Matrix.det_diagonal]; exact hd'.ne')
    rw [Matrix.det_diagonal, abs_of_pos hd', Matrix.diagonal_toLin'] at hm
    exact hm
  change volume.restrict _ = _ • volume.map (F ∘ U)
  rw [← Measure.map_map hF hU.measurable, hU.map_eq, ← he,
    ← Measure.restrict_map hF measurableSet_Icc, ← Measure.restrict_smul, hs]

theorem integral_box (hd : ∀ i, 0 < d i) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 d))) :
    (∫ x in Icc 0 d, f x) = (∏ i, d i) * ∫ q : ι → I, f (fun i => d i * (q i).val) := by
  have h : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
  have hM : Measurable (fun (q : ι → I) i => d i * (q i).val) := by fun_prop
  rw [volume_box hd] at hf ⊢
  have hs := hf.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr h).ne')
  rw [integral_smul_measure, ENNReal.toReal_ofReal h.le, smul_eq_mul,
    integral_map hM.aemeasurable hs]

theorem integral_box_of_continuousOn (hd : ∀ i, 0 < d i) {f : E → ℝ}
    (hf : ContinuousOn f (Icc 0 d)) :
    (∫ x in Icc 0 d, f x) = (∏ i, d i) * ∫ q : ι → I, f (fun i => d i * (q i).val) :=
  integral_box hd (hf.aestronglyMeasurable measurableSet_Icc)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
