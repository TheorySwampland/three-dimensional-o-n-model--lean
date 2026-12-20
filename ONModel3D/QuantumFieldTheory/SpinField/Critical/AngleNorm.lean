module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusDensity
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Angular distance to the origin on the dual circle. An even density
can be evaluated at this distance, including at the periodic seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set Real Filter
open scoped ENNReal

def angleNorm (t : UnitAddCircle) : ℝ := 2 * π * ‖t‖

theorem continuous_angleNorm : Continuous angleNorm := continuous_norm.const_mul _

theorem angleNorm_nonneg (t : UnitAddCircle) : 0 ≤ angleNorm t := by
  unfold angleNorm
  positivity

theorem angleNorm_le (t : UnitAddCircle) : angleNorm t ≤ π := by
  have h := AddCircle.norm_le_half_period 1 (x := t) one_ne_zero
  rw [abs_one] at h
  unfold angleNorm
  nlinarith [pi_pos]

theorem angleNorm_pos {t : UnitAddCircle} (ht : t ≠ 0) : 0 < angleNorm t :=
  mul_pos (by positivity) (norm_pos_iff.mpr ht)

theorem angleNorm_toPhase {x : ℝ} (hx : |x| ≤ π) : angleNorm (toPhase x) = |x| := by
  have hp : 0 < 2*π := by positivity
  unfold angleNorm toPhase
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr,abs_mul,
    abs_of_pos (inv_pos.mpr hp),mul_inv_cancel_left₀ hp.ne']
  rw [abs_one,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_iff₀ hp]
  linarith

variable {c : ℕ → ℝ} {g : ℝ → ℝ}

theorem AngularDensity.measurable_radial (h : AngularDensity c g) :
    Measurable fun t => g (angleNorm t) := by
  apply measurable_of_measurable_on_compl_singleton (0:UnitAddCircle)
  let p : {t : UnitAddCircle | t ≠ 0} → Ioc (0:ℝ) π :=
    fun t => ⟨angleNorm t.val,angleNorm_pos t.property,angleNorm_le t.val⟩
  have hp : Measurable p := by
    unfold p
    exact Measurable.subtype_mk (continuous_angleNorm.comp continuous_subtypeVal).measurable
  have hm : Antitone fun x : Ioc (0:ℝ) π => g x.val :=
    fun x y hxy => h.decreasing x.property y.property hxy
  exact hm.measurable.comp hp

theorem AngularDensity.radial_projection (h : AngularDensity c g) {x : ℝ} (hx : x ∈ Icc (-π) π) :
    g (angleNorm (toPhase x)) = g x := by
  rw [angleNorm_toPhase (abs_le.mpr hx)]
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0,h.even]

theorem map_density_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Measurable f) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (fun x => w (f x))).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    Measure.restrict_map hf hs,lintegral_map hw hf]

theorem AngularDensity.phaseLaw_density (h : AngularDensity c g) :
    phaseLaw g = phaseHaar.withDensity (fun t => ENNReal.ofReal (2*π*g (angleNorm t))) := by
  let w (t : UnitAddCircle) := ENNReal.ofReal (g (angleNorm t))
  have hm : Measurable w := h.measurable_radial.ennreal_ofReal
  have he : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume.restrict (Icc (-π) π)]
      (fun x => w (toPhase x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact congrArg ENNReal.ofReal (h.radial_projection hx).symm
  rw [phaseLaw,withDensity_congr_ae he,map_density_comp continuous_toPhase.measurable hm,
    toPhase_map_volume,withDensity_smul_measure,← withDensity_smul _ hm]
  congr 1
  exact funext fun t => (ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π)).symm

theorem AngularDensity.derivative (h : AngularDensity c g) :
    ∀ᵐ t ∂phaseHaar, ((phaseLaw g).rnDeriv phaseHaar t).toReal = 2*π * g (angleNorm t) := by
  rw [h.phaseLaw_density]
  have hm : Measurable fun t => ENNReal.ofReal (2*π*g (angleNorm t)) :=
    (measurable_const.mul h.measurable_radial).ennreal_ofReal
  filter_upwards [Measure.rnDeriv_withDensity phaseHaar hm] with t ht
  rw [ht,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (h.nonneg _))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
