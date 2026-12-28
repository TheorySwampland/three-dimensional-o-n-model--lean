module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Analysis.Fourier.AddCircle

/-! Fourier inversion on the relative angle uses probability Haar measure
on both circles. In particular the constant mode is the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory StatisticalMechanics.PhaseDiagram AddCircle
open scoped ComplexConjugate

theorem phase_surjective : Function.Surjective (@toCircle 1) := by
  intro u
  obtain ⟨x,hx⟩ := (homeomorphCircle one_ne_zero).surjective u
  exact ⟨x, (homeomorphCircle_apply _ _).symm.trans hx⟩

private theorem phase_preserving :
    MeasurePreserving (@toCircle 1) haarAddCircle XY.uniform := by
  let μ := (haarAddCircle : Measure UnitAddCircle)
  let ν := μ.map toCircle
  have hm := (continuous_toCircle (T := 1)).measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : ν.IsMulLeftInvariant := by
    constructor
    intro u
    obtain ⟨x,rfl⟩ := phase_surjective u
    have he : (fun z => toCircle x * z) ∘ toCircle = toCircle ∘ (fun y => x + y) :=
      funext fun y => (toCircle_add x y).symm
    unfold ν
    rw [Measure.map_map (measurable_const_mul (toCircle x)) hm, he,
      ← Measure.map_map hm (measurable_const_add x), map_add_left_eq_self]
  refine ⟨hm, ?_⟩
  have he := Measure.isMulInvariant_eq_smul_of_compactSpace ν XY.uniform
  have hu := congrArg (fun ρ : Measure Circle => ρ Set.univ) he
  simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  norm_cast at hu
  exact he.trans (by rw [← hu, one_smul])

def mode (P : Circle → ℝ) (n : ℕ) : ℂ :=
  ∫ u, (↑(u⁻¹ ^ n) : ℂ) * (P u : ℂ) ∂XY.uniform

variable {P : Circle → ℝ} (hP : Continuous P)

def liftAngle : C(UnitAddCircle, ℂ) :=
  ⟨fun x => (P (toCircle x) : ℂ), Complex.continuous_ofReal.comp (hP.comp continuous_toCircle)⟩

theorem liftMode (n : ℕ) : fourierCoeff (liftAngle hP) (n : ℤ) = mode P n := by
  have h : Continuous fun u : Circle => (↑(u⁻¹ ^ n) : ℂ) * (P u : ℂ) := by fun_prop
  rw [mode, ← phase_preserving.map_eq, integral_map phase_preserving.aemeasurable
    h.aestronglyMeasurable, fourierCoeff]
  simp only [liftAngle, ContinuousMap.coe_mk, smul_eq_mul, fourier_apply, neg_smul,
    natCast_zsmul, toCircle_neg, toCircle_nsmul, inv_pow]

theorem liftMode_neg (n : ℕ) : fourierCoeff (liftAngle hP) (-(n : ℤ)) = conj (mode P n) := by
  rw [← liftMode hP n, fourierCoeff, fourierCoeff, ← integral_conj]
  simp only [neg_neg, smul_eq_mul, fourier_neg, map_mul, starRingEnd_self_apply,
    liftAngle, ContinuousMap.coe_mk, Complex.conj_ofReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
