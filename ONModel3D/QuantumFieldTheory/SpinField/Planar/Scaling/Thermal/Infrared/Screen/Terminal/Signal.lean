module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Decode
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch

/-! Smooth the response of the true separating spins by the radial decoder. The approximation is uniform in the boundary configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
open Finset LayerBridge.Surface
open scoped Classical
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν : ProbabilityMeasure Ω} {W A B V : Finset Site}
    {F G : Ω → ℝ}

variable {s X : ℝ}
open White.Predict (continuous_vector)

theorem signal (β : ℝ) (ν : ProbabilityMeasure Ω) (hf : Test F 1)
    (hx : 0 < X) (hs : 1 ≤ s) (W : Finset Site) :
    let Y := Ramp.flat W s
    ∃ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧
      ∀ G : Ω → ℝ, Test G 1 →
      |(∫ σ, G σ * (answer β ν W F ∘ read W) σ ∂ν.toMeasure) -
        ∫ σ, G σ * Gaussian.smooth q (vector X Y σ) ∂ν.toMeasure| ≤
      (24 * |β|) * (W.card * (8 * Real.sqrt X / s)) := by
  intro Y
  obtain ⟨D,hm,he⟩ := decode hx hs W
  let q := answer β ν W F ∘ D
  have ht := test_answer β ν W hf
  have hq : Test q 1 := ht.comp hm
  have hu (σ : Ω) : |(answer β ν W F ∘ read W) σ - Gaussian.smooth q (vector X Y σ)| ≤
      (24 * |β|) * (W.card * (8 * Real.sqrt X / s)) := by
    let ρ := Gaussian.law (Coord Y)
    let J (z : Gaussian.Table (Coord Y)) (i : ↥W) :=
      ‖(D (vector X Y σ + z) i).val - (σ i.val).val‖
    have hi (i) : Integrable (fun z => J z i) ρ := by
      have hm' : Measurable (fun z => (D (vector X Y σ + z) i).val) :=
        measurable_subtypeVal.comp ((measurable_pi_apply i).comp
          (hm.comp (measurable_const.add measurable_id)))
      exact Integrable.of_bound (hm'.sub measurable_const).norm.aestronglyMeasurable 2
        (.of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          refine (norm_sub_le _ _).trans ?_
          simp [mem_sphere_zero_iff_norm.mp (D (vector X Y σ + z) i).property,
            mem_sphere_zero_iff_norm.mp (σ i.val).property,one_add_one_eq_two])
    have hj := integrable_finsetSum Finset.univ fun i _ => hi i
    let k := fun z => q (vector X Y σ + z)
    have hk : Test k 1 := hq.comp (measurable_const.add measurable_id)
    have hu : Gaussian.smooth q (vector X Y σ) = ∫ z, k z ∂ρ := by
      unfold Gaussian.smooth k ρ
      exact integral_congr_ae (.of_forall fun z => congrArg q (add_comm z _))
    rw [hu,abs_sub_comm]
    have ha := integral_const (μ := ρ) (answer β ν W F (read W σ))
    rw [probReal_univ,one_smul] at ha
    rw [Function.comp_apply,← ha,← integral_sub (hk.integrable _) (integrable_const _)]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (((hk.integrable ρ).sub' (integrable_const _)).abs) (hj.const_mul (24 * |β|))
      fun z => variation β ν hf (D (vector X Y σ + z)) (read W σ)).trans ?_)
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] using
      (sum_le_sum (s := Finset.univ) fun i _ => he σ i)
  refine ⟨q,hq,fun G hg => ?_⟩
  have hv : Test (fun σ => Gaussian.smooth q (vector X Y σ)) 1 :=
    (Gaussian.smooth_test hq).comp (continuous_vector X Y).measurable
  rw [← integral_sub ((hg.mul (read_test ht)).integrable ν.toMeasure)
    ((hg.mul hv).integrable ν.toMeasure)]
  refine Gap.Report.Test.mean ⟨(hg.1.mul (read_test ht).1).sub (hg.1.mul hv.1),fun σ => ?_⟩ _
  simp only [Pi.sub_apply,Pi.mul_apply,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 σ)).trans (hu σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
