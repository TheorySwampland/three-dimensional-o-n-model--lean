module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Blend
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Replace the coordinates of a spin in two orthogonal planes at a fixed sum of their
squared lengths. The spin keeps its uniform law,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory Set
open QuantumFieldTheory.SpinField.Critical.Charge
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal unitInterval

variable {N : ℕ+} {a b c d : Fin N}

/-- A function of the direction in the open unit ball. -/
def cone (f : Spin N → ℝ≥0∞) (x : SpinSpace N) : ℝ≥0∞ :=
  if h : x ≠ 0 ∧ ‖x‖ < 1 then
    f ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.1)]⟩ else 0

theorem measurable_cone {f : Spin N → ℝ≥0∞} (hf : Measurable f) : Measurable (cone f) := by
  have hs : MeasurableSet {x : SpinSpace N | x ≠ 0 ∧ ‖x‖ < 1} :=
    (measurableSet_singleton _).compl.inter (measurableSet_lt measurable_norm measurable_const)
  have hm : Measurable fun x : {x : SpinSpace N | x ≠ 0 ∧ ‖x‖ < 1} => ‖x.val‖⁻¹ • x.val :=
    (measurable_subtypeVal.norm.inv).smul measurable_subtypeVal
  exact Measurable.dite (f := fun x : {x : SpinSpace N | x ≠ 0 ∧ ‖x‖ < 1} =>
    f ⟨‖x.val‖⁻¹ • x.val, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property.1)]⟩)
    (hf.comp (hm.subtype_mk (h := fun x => by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property.1)]))) measurable_const hs

theorem lintegral_cone (N : ℕ+) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ f : Spin N → ℝ≥0∞, Measurable f →
    ∫⁻ x, cone f x = C * ∫⁻ s, f s ∂sphereLaw N := by
  let S := (volume : Measure (SpinSpace N)).toSphere
  let ν := Measure.volumeIoiPow (Module.finrank ℝ (SpinSpace N) - 1)
  let r : Ioi (0:ℝ) := ⟨1, one_pos⟩
  have hν : ν (Iio r) = ENNReal.ofReal
      (1 / (((Module.finrank ℝ (SpinSpace N) - 1 : ℕ) : ℝ) + 1)) := by
    rw [Measure.volumeIoiPow_apply_Iio, one_pow]
  have hS0 : S univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hS1 : S univ ≠ ⊤ := measure_ne_top _ _
  have hS : S = S univ • sphereLaw N := by
    change S = S univ • (S univ)⁻¹ • S
    rw [smul_smul, ENNReal.mul_inv_cancel hS0 hS1, one_smul]
  refine ⟨S univ * ν (Iio r), mul_ne_zero hS0 ?_, ENNReal.mul_ne_top hS1 ?_, fun f hf => ?_⟩
  · rw [hν]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [hν]
    exact ENNReal.ofReal_ne_top
  have hp := (volume : Measure (SpinSpace N)).measurePreserving_homeomorphUnitSphereProd
  have h0 : ∫⁻ x, cone f x = ∫⁻ x in {(0 : SpinSpace N)}ᶜ, cone f x := by
    rw [restrict_compl_singleton]
  have hm : Measurable fun p : Spin N × Ioi (0:ℝ) => f p.1 * (Iio r).indicator 1 p.2 :=
    (hf.comp measurable_fst).mul ((measurable_one.indicator measurableSet_Iio).comp measurable_snd)
  have h1 (x : ({0}ᶜ : Set (SpinSpace N))) : cone f x.val =
      f (homeomorphUnitSphereProd (SpinSpace N) x).1 *
        (Iio r).indicator 1 (homeomorphUnitSphereProd (SpinSpace N) x).2 := by
    have hx : x.val ≠ 0 := x.property
    have hr : (homeomorphUnitSphereProd (SpinSpace N) x).2 ∈ Iio r ↔ ‖x.val‖ < 1 := by
      rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hn : ‖x.val‖ < 1
    · rw [cone, dite_eq_left ⟨hx,hn⟩, indicator_of_mem (hr.mpr hn), Pi.one_apply, mul_one]
      exact congrArg f (Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe _ _).symm)
    · rw [cone, dite_eq_right (fun h => hn h.2), indicator_of_notMem (mt hr.mp hn), mul_zero]
  rw [h0, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  simp only [h1]
  rw [hp.lintegral_comp hm, lintegral_prod_mul hf.aemeasurable
    (measurable_one.indicator measurableSet_Iio).aemeasurable,
    lintegral_indicator_one measurableSet_Iio]
  have h2 : ∫⁻ s, f s ∂S = S univ * ∫⁻ s, f s ∂sphereLaw N := by
    conv_lhs => rw [hS]
    rw [lintegral_smul_measure, smul_eq_mul]
  change (∫⁻ s, f s ∂S) * ν (Iio r) = _
  rw [h2, mul_right_comm]

/-- Choose the share of the first plane and the phases of a spin. -/
def share (h : Distinct a b c d) (p : Spin N × I × Circle × Circle) : Spin N :=
  ⟨deal a b c d p.1.val p.2, by
    rw [mem_sphere_zero_iff_norm, norm_deal h, norm_eq_of_mem_sphere]⟩

theorem continuous_share (h : Distinct a b c d) : Continuous (share h) :=
  ((continuous_deal h).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

theorem share_preserving (h : Distinct a b c d) :
    MeasurePreserving (share h) ((sphereLaw N).prod dealLaw) (sphereLaw N) := by
  refine ⟨(continuous_share h).measurable, Measure.ext fun A hA => ?_⟩
  obtain ⟨C,hC0,hC1,hC⟩ := lintegral_cone N
  refine (ENNReal.mul_right_inj hC0 hC1).mp ?_
  let f : Spin N → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  let g (s : Spin N) : ℝ≥0∞ := ∫⁻ q, f (share h (s,q)) ∂dealLaw
  have hm : Measurable fun p => f (share h p) := hf.comp (continuous_share h).measurable
  have hg : Measurable g := hm.lintegral_prod_right'
  have h1 : (sphereLaw N) A = ∫⁻ s, f s ∂sphereLaw N := (lintegral_indicator_one hA).symm
  have h2 : ((sphereLaw N).prod dealLaw).map (share h) A = ∫⁻ s, g s ∂sphereLaw N := by
    rw [← lintegral_indicator_one hA, lintegral_map hf (continuous_share h).measurable,
      lintegral_prod _ hm.aemeasurable]
  rw [h1, h2, ← hC f hf, ← hC g hg, ← lintegral_average h (measurable_cone hf)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ≠ 0 ∧ ‖x‖ < 1
  · rw [cone, dite_eq_left hx]
    refine lintegral_congr fun q => ?_
    have hn := norm_deal h x q
    have h0 : deal a b c d x q ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact norm_ne_zero_iff.mpr hx.1
    rw [cone, dite_eq_left ⟨h0, hn ▸ hx.2⟩]
    refine congrArg f (Subtype.ext ?_)
    change deal a b c d (‖x‖⁻¹ • x) q = ‖deal a b c d x q‖⁻¹ • deal a b c d x q
    rw [deal_smul h _ _ (inv_nonneg.mpr (norm_nonneg _)), hn]
  · rw [cone, dite_eq_right hx]
    refine ((lintegral_congr fun q => ?_).trans lintegral_zero).symm
    rw [cone, dite_eq_right]
    rintro ⟨h0,h1⟩
    rw [← norm_ne_zero_iff, norm_deal h] at h0
    rw [norm_deal h] at h1
    exact hx ⟨norm_ne_zero_iff.mp h0, h1⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
