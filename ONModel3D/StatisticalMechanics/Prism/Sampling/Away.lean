module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! Smooth tests away from the origin for the point support argument
in prism/sampling.md, lines 95–99. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter Set
open scoped ContDiff Topology

variable {f : ℝ → ℂ}

private theorem smooth_half (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : f =ᶠ[𝓝 0] 0) {s : Set ℝ} (ho : IsOpen s) (hb : frontier s = {0}) :
    ContDiff ℝ ∞ (s.indicator f) ∧ HasCompactSupport (s.indicator f) ∧
      tsupport (s.indicator f) ⊆ s := by
  have hsub : Function.support (s.indicator f) ⊆ Function.support f := by
    rw [support_indicator]
    exact inter_subset_right
  have ht : tsupport (s.indicator f) ⊆ s := by
    intro x hx
    have hx' : x ∈ tsupport f := closure_mono hsub hx
    have hcl : x ∈ closure s := closure_mono support_indicator_subset hx
    by_contra hn
    have he : x = 0 := by
      rw [← mem_singleton_iff, ← hb, frontier, ho.interior_eq]
      exact ⟨hcl, hn⟩
    exact notMem_tsupport_iff_eventuallyEq.mpr hz (he ▸ hx')
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hs.mono hsub, ht⟩
  by_cases hx : x ∈ tsupport (s.indicator f)
  · apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds (ht hx)] with y hy
    exact indicator_of_mem hy _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem exists_away_split (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : f =ᶠ[𝓝 0] 0) :
    ∃ g h : ℝ → ℂ, f = g + h ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport g ⊆ Ioi 0 ∧ tsupport h ⊆ Iio 0 := by
  obtain ⟨hg, hsg, htg⟩ := smooth_half hf hs hz isOpen_Ioi frontier_Ioi
  obtain ⟨hh, hsh, hth⟩ := smooth_half hf hs hz isOpen_Iio frontier_Iio
  refine ⟨_, _, ?_, hg, hsg, hh, hsh, htg, hth⟩
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_gt]
  · simpa using hz.eq_of_nhds
  · simp [hx, hx.not_gt]

private theorem shift_interval {K : Set ℝ} (hc : IsCompact K)
    (ha : K ⊆ Ioi 0 ∨ K ⊆ Iio 0) :
    ∃ t ε : ℝ, 0 < ε ∧ ε < |t| ∧ ∀ x ∈ K, x + t ∈ Icc (-ε) ε := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨2, 1, zero_lt_one, by norm_num, fun _ hx => hx.elim⟩
  obtain ⟨a, hmin⟩ := hc.exists_isLeast hn
  obtain ⟨b, hmax⟩ := hc.exists_isGreatest hn
  have hab : a ≤ b := hmin.2 hmax.1
  -- Translation by -(a+b) sends [a,b] to [-b,-a]. Since a,b have the
  -- same strict sign, its magnitude exceeds both endpoint magnitudes.
  rcases ha with hp | hn
  · have h : 0 < a := hp hmin.1
    refine ⟨-(a+b), b, h.trans_le hab, lt_of_lt_of_le ?_ (neg_le_abs _), fun x hx => ?_⟩
    · linarith
    · constructor <;> linarith [hmin.2 hx, hmax.2 hx]
  · have h : b < 0 := hn hmax.1
    refine ⟨-(a+b), -a, neg_pos.mpr (hab.trans_lt h), lt_of_lt_of_le ?_ (le_abs_self _),
      fun x hx => ?_⟩
    · linarith
    · constructor <;> linarith [hmin.2 hx, hmax.2 hx]

theorem exists_shift_away (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (ha : tsupport f ⊆ Ioi 0 ∨ tsupport f ⊆ Iio 0) :
    ∃ (t ε : ℝ) (g : ℝ → ℂ), 0 < ε ∧ ε < |t| ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ Icc (-ε) ε ∧ f = (fun x => g (x+t)) := by
  obtain ⟨t, ε, he, ht, hk⟩ := shift_interval hs.isCompact ha
  refine ⟨t, ε, f ∘ (fun x => x - t), he, ht,
    hf.comp (contDiff_id.sub contDiff_const), ?_, by funext x; simp⟩
  intro x hx
  have hm : x - t ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.sub continuous_const) hx
  simpa only [sub_add_cancel] using hk _ hm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
