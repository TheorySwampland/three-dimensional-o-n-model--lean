module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Binary
import Mathlib.Tactic.Linarith

/-! Local replacement on pulse paths. Expanding each straight segment
into its four pulses reduces every matching of endpoints to binary
words. Thus the two elementary changes suffice in every straight context. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

/-- A difference is tested only when each completed word is horizontal. -/
def Independent (J : Path → ℝ) (p q : Path) : Prop :=
  ∀ u v u' v' : Path, Straight (u ++ p ++ v) → Straight (u' ++ p ++ v') →
    J (u ++ p ++ v) - J (u ++ q ++ v) =
      J (u' ++ p ++ v') - J (u' ++ q ++ v')

/-- The straight segment and the opposite pair of swaps are the only
changes to be checked on the physical table. -/
structure LocalSteps (J : Path → ℝ) : Prop where
  flat : Independent J (pulses period) [.flat]
  pair : ∀ w : PulseWord,
    Independent J (pulses (xy ++ w ++ yx)) (pulses (yx ++ w ++ xy))

private structure Change (J : Path → ℝ) (p q : Path) : Prop where
  ends : endpoint p = endpoint q
  diff : Independent J p q

variable {J : Path → ℝ}

namespace Change

variable {p q r u v : Path}

private theorem move (h : Change J p q) (hs : Straight (u ++ p ++ v)) :
    Straight (u ++ q ++ v) := by
  obtain ⟨n, hn⟩ := hs
  exact ⟨n, (endpoint_wrap h.ends u v).symm.trans hn⟩

private theorem refl (J : Path → ℝ) (p : Path) : Change J p p :=
  ⟨rfl, fun _ _ _ _ _ _ => (sub_self _).trans (sub_self _).symm⟩

private theorem symm (h : Change J p q) : Change J q p := by
  refine ⟨h.ends.symm, fun u v u' v' hs ht => ?_⟩
  have back (a b : Path) (hb : Straight (a ++ q ++ b)) : Straight (a ++ p ++ b) := by
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, (endpoint_wrap h.ends a b).trans hn⟩
  linarith only [h.diff u v u' v' (back _ _ hs) (back _ _ ht)]

private theorem trans (h : Change J p q) (h' : Change J q r) : Change J p r := by
  refine ⟨h.ends.trans h'.ends, fun u v u' v' hs ht => ?_⟩
  linarith only [h.diff u v u' v' hs ht, h'.diff u v u' v' (h.move hs) (h.move ht)]

private theorem wrap (h : Change J p q) (a b : Path) :
    Change J (a ++ p ++ b) (a ++ q ++ b) := by
  refine ⟨endpoint_wrap h.ends a b, fun u v u' v' hs ht => ?_⟩
  simpa only [List.append_assoc] using
    h.diff (u ++ a) (b ++ v) (u' ++ a) (b ++ v')
      (by simpa only [List.append_assoc] using hs)
      (by simpa only [List.append_assoc] using ht)

end Change

namespace LocalSteps

private theorem binary (h : LocalSteps J) {p q : PulseWord} (hm : Moves p q) :
    Change J (pulses p) (pulses q) := by
  induction hm with
  | refl p => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons i _ ih =>
    simpa only [List.append_nil] using! ih.wrap [.pulse i] []
  | pair a w b =>
    have hs := same_pair w
    have he : endpoint (pulses (xy ++ w ++ yx)) = endpoint (pulses (yx ++ w ++ xy)) := by
      rw [endpoint_pulses, endpoint_pulses, hs.length, hs.charge, hs.area]
    simpa only [pulses_append] using
      (Change.mk he (h.pair w)).wrap (pulses a) (pulses b)

private theorem expand (h : LocalSteps J) (p : Path) :
    ∃ w : PulseWord, Change J p (pulses w) := by
  induction p with
  | nil => exact ⟨[], .refl _ _⟩
  | cons i p ih =>
    obtain ⟨w, hw⟩ := ih
    cases i with
    | pulse i =>
      exact ⟨i :: w, by simpa only [List.append_nil] using! hw.wrap [.pulse i] []⟩
    | flat =>
      have he : Change J (.flat :: p) (pulses period ++ p) := by
        simpa only [List.nil_append] using! (Change.mk endpoint_period h.flat).symm.wrap [] p
      refine ⟨period ++ w, he.trans ?_⟩
      rw [pulses_append]
      simpa only [List.append_nil] using hw.wrap (pulses period) []

/-- The two physical tests imply the full locality needed for the
algebra of the long repeated word. -/
theorem full (h : LocalSteps J) : Path.Local J := by
  intro p q he
  obtain ⟨p', hp⟩ := h.expand p
  obtain ⟨q', hq⟩ := h.expand q
  have h' := hp.ends.symm.trans (he.trans hq.ends)
  rw [endpoint_pulses, endpoint_pulses] at h'
  have hs : Same p' q' :=
    ⟨congrArg Frame.length h', congrArg Frame.charge h', congrArg Frame.area h'⟩
  exact ((hp.trans (h.binary (Moves.of_same hs))).trans hq.symm).diff

end LocalSteps

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
