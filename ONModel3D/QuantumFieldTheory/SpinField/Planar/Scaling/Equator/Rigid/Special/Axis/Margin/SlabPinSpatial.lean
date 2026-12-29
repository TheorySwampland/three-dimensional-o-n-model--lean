module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegralGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! The planar diagonal is null, and its subcritical power is locally integrable in physical coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Set MeasureTheory QFTInfra.Foundation
open Critical.Rotation (Plane)

theorem slab_spatial_ae_ne :
    ∀ᵐ x : Point 2 × Point 2, (Reading.event x.1).2 ≠ (Reading.event x.2).2 := by
  have h : ∀ᵐ u : (ℝ × ℝ) × (Plane × Plane), u.2.1 ≠ u.2.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae Transfer.plane_ae_ne
  exact (physicalPair_preserving.symm physicalPair).quasiMeasurePreserving.ae h

theorem slab_spatial_weight_locallyIntegrable {q : ℝ} (hq : q < 2) :
    LocallyIntegrable (fun x : Point 2 × Point 2 =>
      ‖(Reading.event x.1).2 - (Reading.event x.2).2‖ ^ (-q)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let time (x : Point 2 × Point 2) : ℝ × ℝ := ((Reading.event x.1).1, (Reading.event x.2).1)
  let space (x : Point 2 × Point 2) : Plane × Plane := ((Reading.event x.1).2, (Reading.event x.2).2)
  have ht : Continuous time :=
    ((continuous_fst.comp Reading.event.continuous).comp continuous_fst).prodMk
      ((continuous_fst.comp Reading.event.continuous).comp continuous_snd)
  have hs : Continuous space :=
    ((continuous_snd.comp Reading.event.continuous).comp continuous_fst).prodMk
      ((continuous_snd.comp Reading.event.continuous).comp continuous_snd)
  let T := time '' K
  let V := space '' K
  have hT : IsCompact T := hK.image ht
  have hV : IsCompact V := hK.image hs
  let w (p : Plane × Plane) := ‖p.1 - p.2‖ ^ (-q)
  have hiT : Integrable (T.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hT.measurableSet).mpr (integrableOn_const hT.measure_lt_top.ne)
  have hiV : Integrable (V.indicator w) :=
    (integrable_indicator_iff hV.measurableSet).mpr
      ((Transfer.plane_pair_locallyIntegrable hq).integrableOn_isCompact hV)
  have hi : Integrable (fun u : (ℝ × ℝ) × (Plane × Plane) =>
      T.indicator (fun _ => (1 : ℝ)) u.1 * V.indicator w u.2) := by
    rw [Measure.volume_eq_prod]
    exact hiT.mul_prod hiV
  have hp := (physicalPair_preserving.symm physicalPair).integrable_comp_of_integrable hi
  refine hp.integrableOn.congr_fun ?_ hK.measurableSet
  intro x hx
  change T.indicator (fun _ => (1 : ℝ)) (time x) * V.indicator w (space x) = _
  rw [indicator_of_mem (mem_image_of_mem time hx), one_mul, indicator_of_mem (mem_image_of_mem space hx)]

theorem slab_spatial_weight_three_halves :
    LocallyIntegrable (fun x : Point 2 × Point 2 =>
      ‖(Reading.event x.1).2 - (Reading.event x.2).2‖ ^ (-(3 / 2) : ℝ)) volume :=
  slab_spatial_weight_locallyIntegrable (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
