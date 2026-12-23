module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Operator
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Nonnegative continuous test functions separate extended valued densities, and they can be supported in any prescribed neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology NNReal

variable {U : Space → ℝ≥0∞} {b : Space → ℝ} {f g : Space → ℝ≥0∞} {x : Space} {O : Set Space}

theorem exists_plateau (x : Space) : ∃ b, Test b ∧ ∀ y ∈ ball x 1, b y = 1 := by
  let β : ContDiffBump x := ⟨1,2,one_pos,one_lt_two⟩
  exact ⟨β,⟨β.continuous,β.hasCompactSupport,fun y => β.nonneg⟩,
    fun y hy => β.one_of_mem_closedBall (ball_subset_closedBall hy)⟩

theorem exists_test (hO : IsOpen O) (hx : x ∈ O) :
    ∃ b, Test b ∧ b x = 1 ∧ ∀ y, y ∉ O → b y = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hO x hx
  let β : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨β,⟨β.continuous,β.hasCompactSupport,fun y => β.nonneg⟩,
    β.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le),fun y hy => ?_⟩
  exact β.zero_of_le_dist (not_lt.mp fun hd => hy (hs hd))

theorem Test.lintegral_finite (hb : Test b) : (∫⁻ y, ENNReal.ofReal (b y)) ≠ ∞ :=
  (hb.continuous.integrable_of_hasCompactSupport hb.compact).lintegral_lt_top.ne

theorem Test.lintegral_pos (hb : Test b) (hx : b x = 1) : (∫⁻ y, ENNReal.ofReal (b y)) ≠ 0 := by
  have hm : Measurable fun y => ENNReal.ofReal (b y) := hb.continuous.measurable.ennreal_ofReal
  refine ((lintegral_pos_iff_support hm).mpr ?_).ne'
  have ho : IsOpen (Function.support fun y => ENNReal.ofReal (b y)) :=
    (ENNReal.continuous_ofReal.comp hb.continuous).isOpen_support
  exact ho.measure_pos _ ⟨x,by simp [hx]⟩

private theorem locally_finite (hf : ∀ b, Test b → (∫⁻ y, f y * ENNReal.ofReal (b y)) ≠ ∞) :
    IsLocallyFiniteMeasure (volume.withDensity f) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨b,hb,h₁⟩ := exists_plateau x
  refine ⟨ball x 1,ball_mem_nhds x one_pos,?_⟩
  rw [withDensity_apply _ measurableSet_ball]
  refine lt_of_le_of_lt ?_ (hf b hb).lt_top
  refine le_trans (setLIntegral_mono' measurableSet_ball
    (g := fun y => f y * ENNReal.ofReal (b y)) fun y hy => ?_) (setLIntegral_le_lintegral _ _)
  rw [h₁ y hy,ENNReal.ofReal_one,mul_one]

/-- Densities with the same finite integrals against all tests agree almost everywhere. -/
theorem ae_eq_of_tests (hf : Measurable f) (hg : Measurable g)
    (he : ∀ b, Test b → (∫⁻ y, f y * ENNReal.ofReal (b y)) = ∫⁻ y, g y * ENNReal.ofReal (b y))
    (hfin : ∀ b, Test b → (∫⁻ y, g y * ENNReal.ofReal (b y)) ≠ ∞) : f =ᵐ[volume] g := by
  have := locally_finite hfin
  have := locally_finite fun b hb => by rw [he b hb]; exact hfin b hb
  rw [← withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun φ => ?_
  have hb : Test fun y => (φ y : ℝ) := by
    refine ⟨NNReal.continuous_coe.comp φ.continuous,?_,fun y => (φ y).coe_nonneg⟩
    exact φ.hasCompactSupport.comp_left (g := ((↑) : ℝ≥0 → ℝ)) rfl
  have hr (f : Space → ℝ≥0∞) (hf : Measurable f) :
      (∫ y, (φ y : ℝ) ∂volume.withDensity f) = (∫⁻ y, f y * ENNReal.ofReal (φ y)).toReal := by
    have hm := hb.continuous.measurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb.nonneg) hm.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hf hm.ennreal_ofReal]
    rfl
  rw [hr f hf,hr g hg,he _ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
