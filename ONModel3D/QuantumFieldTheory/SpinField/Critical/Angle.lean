module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularMeasure
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusMode
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Change from angular frequency to a unit-period circle. The endpoints
may be identified because the angular reference measure has no atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Real Set UnitAddTorus
open scoped ENNReal ComplexConjugate

def toPhase (x : ℝ) : UnitAddCircle := ((2*π)⁻¹ * x : ℝ)

theorem continuous_toPhase : Continuous toPhase := by
  unfold toPhase
  fun_prop

theorem fourier_toPhase (n : ℕ) (x : ℝ) :
    fourier (n:ℤ) (toPhase x) = circleMap 0 1 x ^ n := by
  rw [toPhase,fourier_coe_apply,circleMap_zero,Complex.ofReal_one,one_mul,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

theorem toPhase_map_volume :
    (volume.restrict (Icc (-π) π)).map toPhase =
      ENNReal.ofReal (2*π) • (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  let f (x : ℝ) := (2*π)⁻¹ * x
  have hf : Measurable f := measurable_const.mul measurable_id
  have hm : MeasurePreserving (fun y : ℝ => (y : UnitAddCircle))
      (volume.restrict (Ioc (-(1/2)) (1/2))) AddCircle.haarAddCircle := by
    have h := UnitAddCircle.measurePreserving_mk (-(1/2))
    rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num,AddCircle.volume_eq_smul_haarAddCircle] at h
    simpa only [ENNReal.ofReal_one,one_smul] using h
  have hcell : f ⁻¹' Ioc (-(1/2)) (1/2) = Ioc (-π) π := by
    ext x
    have hpos : 0 < 2*π := by positivity
    simp only [mem_preimage,mem_Ioc,f,← div_eq_inv_mul,lt_div_iff₀ hpos,div_le_iff₀ hpos]
    constructor <;> intro h <;> constructor <;> linarith
  have hR : volume.map f = ENNReal.ofReal (2*π) • (volume : Measure ℝ) := by
    simpa only [f,inv_inv,abs_of_pos (by positivity : 0 < 2*π)] using
      Real.map_volume_mul_left (show (2*π)⁻¹ ≠ (0:ℝ) by positivity)
  rw [show toPhase = (fun y : ℝ => (y : UnitAddCircle)) ∘ f from rfl,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Measure.map_map hm.measurable hf,← hcell,← Measure.restrict_map hf measurableSet_Ioc,
    hR,Measure.restrict_smul,Measure.map_smul,hm.map_eq]
  exact hm.aemeasurable

theorem circle_measure_eq_of_modes {μ ρ : Measure UnitAddCircle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : ∀ n : ℕ, (∫ t, fourier (n:ℤ) t ∂μ) = ∫ t, fourier (n:ℤ) t ∂ρ) :
    μ = ρ := by
  have he (n : ℤ) : (∫ t, fourier n t ∂μ) = ∫ t, fourier n t ∂ρ := by
    rcases n.eq_nat_or_neg with ⟨k,hk | hk⟩
    · exact hk.symm ▸ h k
    · rw [hk]
      simp only [fourier_neg,integral_conj,h]
  let e (t : UnitAddCircle) : UnitAddTorus Unit := fun _ => t
  have hm : Measurable e := Measurable.of_eval fun _ => measurable_id
  have hmap : μ.map e = ρ.map e := by
    apply measure_eq_of_modes
    intro x
    rw [integral_map hm.aemeasurable (mFourier x).continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable (mFourier x).continuous.aestronglyMeasurable]
    simpa only [mFourier,ContinuousMap.coe_mk,Fintype.prod_unique,e] using he (x ())
  have hh := congrArg (Measure.map (fun y : UnitAddTorus Unit => y ())) hmap
  simpa only [Measure.map_map (measurable_pi_apply _) hm,
    show (fun y : UnitAddTorus Unit => y ()) ∘ e = id from rfl,Measure.map_id] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
