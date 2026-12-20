module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Axis
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith

/-! The uniform height in the three-component parametrization of
os/contraction.md, lines 118–126. The diameter is traversed from the
positive pole to the negative pole, with height `1 - 2 * u`. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open MeasureTheory Set
open QuantumFieldTheory.SpinField.Critical.Charge

private theorem map_height :
    (volume : Measure unitInterval).map (fun u => 1 - 2 * u.val) =
      (volume (Metric.closedBall (0 : ℝ) 1))⁻¹ • volume.restrict (Metric.closedBall (0 : ℝ) 1) := by
  let f (t : ℝ) := 1 - 2 * t
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' Metric.closedBall (0 : ℝ) 1 = unitInterval := by
    ext t
    simp only [f, Real.closedBall_eq_Icc, mem_preimage, unitInterval, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hmap : volume.map f = (volume (Metric.closedBall (0 : ℝ) 1))⁻¹ • (volume : Measure ℝ) := by
    have hs := (volume : Measure ℝ).measurePreserving_sub_left 1
    change volume.map ((fun t : ℝ => 1 - t) ∘ (fun t => 2 * t)) = _
    rw [← Measure.map_map hs.measurable (measurable_const_mul 2),
      Real.map_volume_mul_left two_ne_zero, Measure.map_smul _ hs.measurable.aemeasurable,
      hs.map_eq, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num), Real.closedBall_eq_Icc, Real.volume_Icc]
    norm_num
  change (volume : Measure unitInterval).map (f ∘ Subtype.val) = _
  rw [← Measure.map_map hf measurable_subtypeVal, unitInterval.measurePreserving_subtypeVal.map_eq,
    ← hpre, ← Measure.restrict_map hf measurableSet_closedBall, hmap, Measure.restrict_smul]

variable {N : ℕ+} {i j : Fin N}

private noncomputable def axisLine (a : Residual i j) [Subsingleton (Residual i j)] :
    ℝ ≃ₗᵢ[ℝ] Transverse i j where
  toFun t := t • EuclideanSpace.single a 1
  invFun v := v a
  left_inv t := by simp [EuclideanSpace.single]
  right_inv v := by
    ext b
    rw [Subsingleton.elim b a]
    simp [EuclideanSpace.single]
  map_add' s t := add_smul s t _
  map_smul' c t := by rw [RingHom.id_apply, smul_eq_mul, mul_smul]
  norm_map' t := by simp [norm_smul, EuclideanSpace.single, PiLp.norm_single]

theorem axisChord_preserving (a : Residual i j) [Subsingleton (Residual i j)] :
    MeasurePreserving (axisChord a).point (volume : Measure unitInterval) (discLaw i j) := by
  let e := axisLine a
  have he : (Subtype.val ∘ (axisChord a).point) = e ∘ (fun u : unitInterval => 1 - 2 * u.val) := by
    funext u
    ext b
    rw [Subsingleton.elim b a, Function.comp_apply, axisChord_point, Function.comp_apply]
    exact (e.left_inv _).symm
  have hb : e ⁻¹' Metric.closedBall (0 : Transverse i j) 1 = Metric.closedBall (0 : ℝ) 1 := by
    ext t
    simp [Metric.mem_closedBall]
  have hm : Measurable e := e.continuous.measurable
  have hv : volume (Metric.closedBall (0 : Transverse i j) 1) =
      volume (Metric.closedBall (0 : ℝ) 1) := by
    rw [← e.measurePreserving.map_eq, Measure.map_apply hm measurableSet_closedBall, hb]
  refine ⟨(axisChord a).continuous_point.measurable, ?_⟩
  apply (MeasurableEmbedding.subtypeVal measurableSet_closedBall).map_injective
  rw [Measure.map_map measurable_subtypeVal (axisChord a).continuous_point.measurable, he,
    ← Measure.map_map hm (by fun_prop), map_height, Measure.map_smul _ hm.aemeasurable,
    discLaw, discVolume, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
    map_comap_subtypeVal measurableSet_closedBall, hv]
  rw [← hb, ← Measure.restrict_map hm measurableSet_closedBall, e.measurePreserving.map_eq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
