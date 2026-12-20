module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Localization
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Identify
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Cutoff

/-! Half-integer sampling on expanding strips, ising-ii/prism/sampling.md,
lines 95–113. The two signs are identified by the same functional, even
when no normal family of the original functions is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

open Complex
open scoped ContDiff

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C ε : ℝ}
  {f : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {h : ℝ → ℂ}

theorem Samples.eq_of_limit (p : Samples r B C f a) (hc : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε)
    (hn : ∀ x : ℝ, laplace h x ≠ 0) {c : ℂ}
    (hv : ∀ t, Tendsto (fun n => smooth (f n) h t) atTop (𝓝 (c * h t))) (k : ℕ) :
    a k = c := by
  obtain ⟨K,hK⟩ := p.wave_bounds hc hs he hsub
  have hi := hK.identify (v := fun t => c * h t) (continuous_const.mul hc.continuous) hs.mul_left
    (tsupport_mul_subset_right.trans hsub) hv k
  rw [coefficients,laplace_smul] at hi
  exact mul_right_cancel₀ (hn (halfIndex k)) hi

theorem AxisLimit.constant {G : (ℝ → ℂ) → ℂ} (hl : AxisLimit f G)
    (p : Samples r B C f a) (q : Samples r B C (fun n z => f n (-z)) b) :
    ∃ c : ℂ, (∀ k, a k = c) ∧ (∀ k, b k = c) := by
  obtain ⟨χ,hc,hs,hχ,hb,hn⟩ := exists_cutoff
  have ho := hl.atOrigin p q
  have hv (t : ℝ) : Tendsto (fun n => smooth (f n) χ t) atTop (𝓝 (G χ * χ t)) := by
    have hu := hl.shift hc hs t
    have ht : ContDiff ℝ ∞ (fun x => χ (x+t)) := hc.comp (contDiff_id.add contDiff_const)
    have hk : HasCompactSupport (fun x => χ (x+t)) := hs.comp_homeomorph (Homeomorph.addRight t)
    rw [ho.apply hc hs hχ ht hk,zero_add] at hu
    exact hu
  refine ⟨G χ,p.eq_of_limit hc hs one_pos hb hn hv,
    q.eq_of_limit (h := fun x => χ (-x)) (hc.comp contDiff_id.neg) (hs.comp_homeomorph (Homeomorph.neg ℝ)) one_pos
      (tsupport_neg hb) ?_ ?_⟩
  · intro x
    simpa only [laplace_neg, ofReal_neg] using hn (-x)
  · intro t
    simpa only [smooth_neg] using hv (-t)

/-- All limiting half-integer readings on both sides of the origin agree.
The strip rate is the sharp little-oh condition at the logarithmic threshold. -/
theorem Samples.exists_constant (p : Samples r B C f a)
    (q : Samples r B C (fun n z => f n (-z)) b) :
    ∃ c : ℂ, (∀ k, a k = c) ∧ (∀ k, b k = c) := by
  obtain ⟨φ,G,hφ,hl⟩ := p.exists_axisLimit
  exact hl.constant (p.subseq hφ.tendsto_atTop) (q.subseq hφ.tendsto_atTop)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
