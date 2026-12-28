module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Bound
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Positivity

/-! One finite grid controls the Gaussian approximation error
uniformly in a compact family of signals. The required resolution
is independent of the distribution of the public heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory StatisticalMechanics.FixedCenter.Five Metric

variable {B E I : Type} [MetricSpace B] [CompactSpace B] [MetricSpace E] [CompactSpace E]
    [Fintype I] {F : B → E → I → ℝ} {ε : ℝ}
local notation "Y" => (I → ℝ)

private theorem oscillation (hF : Continuous (Function.uncurry F)) (R : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (b : B) (p q : E × Y), dist p q < d → ‖q.2‖ ≤ R →
      |ratio (F b) q - ratio (F b) p| ≤ ε := by
  let G (p : B × E × Y) := ratio (F p.1) p.2
  have hc : Continuous G := by
    have hu : Continuous (fun q : B × E × Y => (F q.1 q.2.1,q.2.2)) :=
      (hF.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
    have hv : Continuous (fun q : B × E × Y => ((0 : Y),q.2.2)) :=
      continuous_const.prodMk continuous_snd.snd
    have h₁ : Continuous (fun p : B × E × Y => weight (F p.1) p.2) := by
      unfold weight
      simpa only [Function.comp_def] using (Heat.continuous_pdf (ι := I) 1).comp hu
    have h₂ : Continuous (fun p : B × E × Y => weight (fun _ => 0) p.2) := by
      unfold weight
      simpa only [Function.comp_def] using (Heat.continuous_pdf (ι := I) 1).comp hv
    exact h₁.div h₂ (fun p => (positive (fun _ : E => (0 : Y)) p.2).ne')
  have hk := (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall (0 : Y) (R + 1))))
    |>.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp hk ε hε
  refine ⟨min d 1,lt_min hd one_pos,fun b p q hpq hq => ?_⟩
  have h₁ := (lt_min_iff.mp hpq).1
  have h₂ := (lt_min_iff.mp hpq).2
  rw [Prod.dist_eq,max_lt_iff] at h₂
  have hp : ‖p.2‖ ≤ R + 1 := by
    have h := dist_triangle p.2 q.2 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith only [h,h₂.2,hq]
  rw [← Real.dist_eq]
  exact (hu (x := (b,q)) ⟨Set.mem_univ _,Set.mem_univ _,
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hq.trans (le_add_of_nonneg_right zero_le_one))⟩
    (y := (b,p)) ⟨Set.mem_univ _,Set.mem_univ _,mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hp)⟩
    (by rw [Prod.dist_eq,dist_self,dist_comm q p]; exact max_lt hd h₁)).le

variable [MeasurableSpace E] [BorelSpace E]

theorem uniform (hF : Continuous (Function.uncurry F)) (hε : 0 < ε) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
    ∀ {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {π : Measure E} [IsProbabilityMeasure π] (P : Partition W I π),
      (∀ p q, P.word p = P.word q → ‖q.2‖ ≤ R → dist p q < d) →
      ∀ b, P.loss (F b) ≤ ε := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let K : ℝ := (moment I + 1) / (ε/4)
  have hn := moment_nonneg I
  have hk : 0 < K := by unfold K; positivity
  have hs : moment I / K ≤ ε/4 := by
    rw [div_le_iff₀ hk]
    unfold K
    rw [mul_div_cancel₀ _ (by positivity : ε/4 ≠ 0)]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨d,hd,ho⟩ := oscillation hF (|M| + K) (show 0 < ε/4 by positivity)
  refine ⟨|M| + K,d,by positivity,hd,?_⟩
  intro W _ _ _ π _ P h b
  have hm : Measurable (F b) := (hF.comp (continuous_const.prodMk continuous_id)).measurable
  have hb (e : E) : ‖F b e‖ ≤ |M| := (hM (b,e) (Set.mem_univ _)).trans (le_abs_self _)
  refine (P.loss_le hm hb hk (show 0 ≤ ε/4 by positivity)
    (fun p q he hq => ho b p q (h p q he hq) hq)).trans ?_
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
end
