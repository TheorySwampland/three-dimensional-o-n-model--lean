module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Circle
import Mathlib.Analysis.Calculus.DSlope

/-! Recover the complex estimate from a real order of vanishing. Every step removes one power by an analytic divided difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Metric
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {C s M : ℝ} {f : ℂ → E} {t : ℂ}

theorem zero_of_power (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ u : ℝ in 𝓝[≠] 0, ‖f u‖ ≤ C * ‖u‖^(k+1)) :
    f 0 = 0 := by
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hv : Tendsto (fun u : ℝ => C * ‖u‖^(k+1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((((continuous_norm.tendsto (0:ℝ)).pow (k+1)).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
    (hf.continuousAt.tendsto.norm.comp ht) hv h) (norm_nonneg _))

theorem peel (h₀ : f 0 = 0) (z : ℂ) :
    ‖z‖ * ‖dslope f 0 z‖ = ‖f z‖ := by
  have he := sub_smul_dslope f 0 z
  rw [h₀,sub_zero,sub_zero] at he
  exact (norm_smul z _).symm.trans (congrArg norm he)

theorem disk (hs : 0 < s) (ht : ‖t‖ ≤ s)
    (hf : ∀ z ∈ closedBall (0:ℂ) s, AnalyticAt ℂ f z)
    (h : ∀ᶠ u : ℝ in 𝓝[≠] 0, ‖f u‖ ≤ C * ‖u‖^k)
    (hb : ∀ z : ℂ, ‖z‖ = s → ‖f z‖ ≤ s^k*M) :
    ‖f t‖ ≤ ‖t‖^k*M := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero,one_mul] at hb ⊢
    have hd : DifferentiableOn ℂ f (closedBall 0 s) :=
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (DifferentiableOn.diffContOnCl (hd.mono closure_ball_subset_closedBall)) ?_ ?_
    · rw [frontier_ball _ hs.ne']
      exact fun z hz => hb z (by simpa using hz)
    rw [closure_ball _ hs.ne']
    simpa using ht
  | succ k ih =>
    have h₀ := zero_of_power (hf _ (mem_closedBall_self hs.le)) h
    rw [← peel h₀,pow_succ',mul_assoc]
    refine mul_le_mul_of_nonneg_left (ih (f := dslope f 0)
      (fun z hz => (hf z hz).dslope _) ?_ ?_) (norm_nonneg _)
    · filter_upwards [h,self_mem_nhdsWithin] with u hu hn
      have he : 0 < ‖(u:ℂ)‖ := norm_pos_iff.mpr
        (Complex.ofReal_ne_zero.mpr (show u ≠ 0 from hn))
      apply le_of_mul_le_mul_left _ he
      rw [peel h₀,Complex.norm_real,mul_left_comm,← pow_succ']
      exact hu
    intro z hz
    apply le_of_mul_le_mul_left _ hs
    rw [← hz,peel h₀,← mul_assoc,← pow_succ',hz]
    exact hb z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
