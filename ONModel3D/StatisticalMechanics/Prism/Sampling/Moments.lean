module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Samples
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Compact

/-! The smoothed strip furnishes all odd moments up to the real truncation
in prism/sampling.md, lines 32–70, with the same logarithmic threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

open Complex
open scoped ContDiff

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C ε : ℝ}
  {f : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {h : ℝ → ℂ}

theorem Samples.wave_bounds (p : Samples r B C f a) (hc : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε) :
    ∃ K : ℝ, WaveBounds r (fun n => B n + ε) K (C * ∫ t, ‖h t‖) (Real.exp (ε/2))
      (fun n => smooth (f n) h) (coefficients a h) := by
  obtain ⟨D,hD,hu⟩ := exists_smooth_bound hc hs p.nonneg
  let K := max D (C * decayConstant h)
  have hk : D ≤ K := le_max_left _ _
  have hk' : C * decayConstant h ≤ K := le_max_right _ _
  have hK := hD.trans hk
  have hm := p.smoothed_samples hc hs he hsub
  refine ⟨K,p.wide,?_,hK,mul_nonneg p.nonneg (integral_nonneg fun _ => norm_nonneg _),
    (Real.exp_pos _).le,?_,?_,?_⟩
  · refine tendsto_atBot.2 fun x => ?_
    filter_upwards [p.rate.eventually (eventually_le_atBot (x-ε))] with n hn
    change B n - 2 * Real.log (r n : ℝ) ≤ x - ε at hn
    linarith
  · filter_upwards [p.strip,p.axis,p.smoothed_strip hc hs he hsub,
      p.wide.eventually (eventually_gt_atTop 0)] with n hn ha hf hn'
    obtain ⟨hd,hb,hd'⟩ := hu _ ha.1 ha.2
    have hr : 0 < (r n : ℝ) := Nat.cast_pos.mpr hn'
    refine ⟨add_nonneg hn.1 he.le,hd,?_,fun t => (hb t).trans hk,fun t => (hd' t).trans hk,?_⟩
    · apply (integrable_norm_iff hd.continuous.aestronglyMeasurable).mp
      simpa only [zero_mul, Real.exp_zero, one_mul, smooth] using
        integrable_inverseLine_exp hr hf.1 hf.2 hr
    · intro t
      refine (norm_inverseLine_le hr hf.1 hf.2 t).trans ?_
      rw [mul_assoc,← Real.exp_add,show (B n+ε) * r n + -(r n:ℝ) * |t| =
        r n * (B n + ε - |t|) by ring]
      exact mul_le_mul_of_nonneg_right (hk'.trans
        (le_mul_of_one_le_right hK (one_le_pow₀ (by simp)))) (Real.exp_pos _).le
  · filter_upwards [hm,p.bounded] with n hn hb k hk₀
    rw [hn k hk₀, coefficients, norm_mul,mul_assoc]
    exact mul_le_mul (hb k hk₀) (norm_compact_moment_le hc.continuous hs hsub k)
      (norm_nonneg _) p.nonneg
  · intro k
    refine ((p.limit k).mul_const (laplace h (halfIndex k))).congr' ?_
    filter_upwards [hm,(tendsto_half p.wide).eventually (eventually_gt_atTop k)] with n hn hk₀
    exact (hn k hk₀).symm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
