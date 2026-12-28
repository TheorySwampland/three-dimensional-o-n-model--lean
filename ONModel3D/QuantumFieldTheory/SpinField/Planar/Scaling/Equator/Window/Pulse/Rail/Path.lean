module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Word
public import UniqueCFT.Entropy.Pulse.Short.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put the strict pulse profiles on the actual guarded rails of a
word. The only comparison required of the signed correction is with
the canonical rails and the corresponding straight segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Pulse.Short
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Pulse.Short

variable {h ε τ k : ℝ} {w : PulseWord} {G : ℝ → ℝ} {I : Path → ℝ}

def margin (ε : ℝ) := ε / (2 - ε)

theorem margin_bounds (hε : 0 < ε) (he : ε < 1 / 4) :
    0 < margin ε ∧ margin ε ≤ 1 := by
  unfold margin
  exact ⟨div_pos hε (by linarith), (div_le_one (by linarith : 0 < 2 - ε)).mpr (by linarith)⟩

theorem speed (hh : 0 < h) (hε : 0 < ε) (he : ε < 1 / 4) :
    Speed 1 h (ε / 4) (1 - margin ε) := by
  obtain ⟨hp, hu⟩ := margin_bounds hε he
  refine ⟨one_pos, hh, by positivity, by linarith, ?_⟩
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_lt_self _ hp

theorem duration_word (h : ℝ) (w : PulseWord) :
    duration h (pulses w) = h * w.length := by
  rw [duration, endpoint_pulses, mul_comm]

/-- Only the index of a guarded pair changes. -/
def reindex {a L M : ℝ} (ha : a = 2) (hl : L = M) (i : Rails.GuardedPair a L) : Pair M := by
  subst a M
  exact i

private theorem parametric_reindex {a L M η m η' m' : ℝ}
    (ha : a = 2) (hl : L = M) (he : η = η') (hm : m = m')
    (i : Rails.GuardedPair a L) (t : Tracks i.val η m)
    (ht : Parametric t.top) (hb : Parametric t.bottom) :
    ∃ u : Tracks (reindex ha hl i).val η' m', Parametric u.top ∧ Parametric u.bottom := by
  subst a M η' m'
  exact ⟨t, ht, hb⟩

def pathPair (s : Speed 1 h τ k) (hw : Pure w) : Pair (h * w.length) :=
  reindex (mul_one 2) (duration_word h w) (s.guardedPair (straight_pulses hw))

private theorem path_parametric (s : Speed 1 h τ k) (hw : Pure w) :
    ∃ t : Tracks (pathPair s hw).val (1 - |k|) (τ * h),
      Parametric t.top ∧ Parametric t.bottom := by
  let p := pulses w
  have hp : Path.Straight p := straight_pulses hw
  have hd := before k p s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  have hk : |k| ≤ 1 := by simpa only [one_mul] using s.subluminal.le
  have hb (x : ℝ) (hx : 0 ≤ x) : |pathBend h τ k p x| ≤ x := by
    have hr := pathBend_sub_of_le k p s.step s.shoulder s.short hx
    rw [hd.1, sub_zero, sub_zero] at hr
    exact hr.trans (mul_le_of_le_one_left hx hk)
  unfold pathPair
  refine parametric_reindex _ _ (by rw [one_mul]) rfl _
    ((Packet.empty s hp).tracks rfl) ?_ ?_
  · refine ⟨pathBend h τ k p, pathDrift h τ k p, hd.2, fun x hx =>
      ⟨hb x hx.1, hasDerivAt_pathDrift _ _ _ _ _, ?_⟩⟩
    simpa only [one_mul] using! s.upperProfile_top p x
  · refine ⟨fun x => -pathBend h τ k p x, fun x => -pathDrift h τ k p x,
      by simp only [hd.2, neg_zero], fun x hx => ⟨by rw [abs_neg]; exact hb x hx.1, ?_, ?_⟩⟩
    · simpa only [mul_neg] using! (hasDerivAt_pathDrift h τ k p x).neg
    · change 2 * 1 - s.lowerProfile p (s.bottom p x) = _
      rw [s.lowerProfile_bottom]
      ring

/-- The value comes from the actual original rails, without any
admissibility, height, or clearance requirements on auxiliary profiles. -/
def Ledger.Original (a : Ledger G) (s : Speed 1 h τ k) (I : Path → ℝ) : Prop :=
  ∀ w : PulseWord, ∀ hw : Pure w,
    a.Signed (pathPair s hw) (flat (pathPair s hw).val.length) (I (pulses w))

theorem Ledger.Original.profiles {a : Ledger G} {s : Speed 1 h (ε / 4) (1 - margin ε)}
    (f : a.Original s I) (hε : 0 < ε) (he : ε < 1 / 4) : a.Profiles I h ε := by
  intro v hv
  have hη : 1 - |1 - margin ε| = margin ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr (margin_bounds hε he).2), sub_sub_cancel]
  have hm : ε / 4 * h = ε * h / 4 := by ring
  have ht := path_parametric s hv
  rw [hη, hm] at ht
  obtain ⟨t, ht, hb⟩ := ht
  exact ⟨pathPair s hv, t, f v hv, fun _ => ⟨ht, hb⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
