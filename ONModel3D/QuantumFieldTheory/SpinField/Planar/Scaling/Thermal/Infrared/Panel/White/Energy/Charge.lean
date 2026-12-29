module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign
import Mathlib.Tactic.Linarith

/-! Integrate the conditional comparison without conditioning on
a successful plan. Zero-weight answer branches are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {β θ r H : ℝ} {D L A C : Finset Site} {ν : ProbabilityMeasure Ω}
    {f g M : Ω → ℝ} {m : Ω → Fin 2 → ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]

theorem predict_integrable (L : Finset Site) (hf : Integrable f μ) :
    Integrable (predict μ L f) μ :=
  integrable_condExp.congr (predict_eq μ L hf)

theorem reward_integrable (L : Finset Site) (hg : Test g 2)
    (hm : ∀ i, Continuous fun σ => m σ i) (θ : ℝ) :
    Integrable (fun σ => Compare.reward (posterior μ L σ) g m θ) μ := by
  refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hm i).continuousOn
  have hb : Test (fun σ => m σ i) B :=
    ⟨(hm i).measurable,fun σ => (Real.norm_eq_abs _).symm.trans_le (hB σ (Set.mem_univ _))⟩
  have h := predict_test μ L (hg.mul hb)
  simpa only [predict,sq] using (h.mul h).integrable μ

theorem charge (hu : Stable β D μ) (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hc : neighborhood D \ D ⊆ C)
    (hf : Test f 1) (hof : DependsOn f (D : Set Site)ᶜ)
    (hm : ∀ i, Continuous fun σ => m σ i) (hb : ∀ i, Test (fun σ => θ * m σ i) 1)
    (ho : ∀ i, DependsOn (fun σ => θ * m σ i) (C : Set Site))
    (hr : r ≤ 1) (hM : Integrable M μ)
    (he : let g := residual μ L (L ∪ C) f
          let q := residual μ L (L ∪ A) f
          ∀ᵐ σ ∂μ, predict μ L (score β D g q) σ ≤
            (1-r)*Compare.reward (posterior μ L σ) g m θ +
              r*predict μ L (fun τ => g τ ^ 2) σ + H*predict μ L M σ) :
    benefit μ (L ∪ A) f ≤
      (1-r) * (∑ y : Answer.Bit, benefit (Answer.weight μ m θ y) L f) +
        r * benefit μ (L ∪ C) f + H*(∫ σ, M σ ∂μ) := by
  let g := residual μ L (L ∪ C) f
  let q := residual μ L (L ∪ A) f
  have hg : Test g 2 := residual_test μ _ _ hf
  have hq : Test q 2 := residual_test μ _ _ hf
  have hs := score_integrable μ β D hg hq
  have hR := (reward_integrable μ L hg hm θ).const_mul (1-r)
  have hv : Integrable (fun σ => g σ^2) μ := by simpa only [sq] using (hg.mul hg).integrable μ
  have hV := (predict_integrable μ L hv).const_mul r
  have hT := (predict_integrable μ L hM).const_mul H
  have h := integral_mono_ae (predict_integrable μ L hs) ((hR.fun_add hV).fun_add hT) he
  rw [integral_add (hR.fun_add hV) hT,integral_add hR hV,
    integral_const_mul,integral_const_mul,integral_const_mul,
    predict_integral μ L hs,predict_integral μ L hv,predict_integral μ L hM] at h
  have hgain := gain μ hu hν ha hl hc hf hof
  have hR' := mul_le_mul_of_nonneg_left (Sign.reward_le μ L C hf hb ho) (sub_nonneg.mpr hr)
  have hV' := congrArg (r * ·) (residual_square μ
    (show L ⊆ L ∪ C from Finset.subset_union_left) hf)
  unfold g q at h
  linarith only [h,hgain,hR',hV']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
