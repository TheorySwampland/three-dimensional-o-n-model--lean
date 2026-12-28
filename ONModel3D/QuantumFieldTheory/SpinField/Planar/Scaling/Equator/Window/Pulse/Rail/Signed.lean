module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Path
public import UniqueCFT.Entropy.Pulse.Run
import Mathlib.Tactic.Linarith

/-! Ordered additivity defines the correction without reference to a
particular retreat. For a flat word the original and reference pairs
coincide, so normalization costs no hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Ledger

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

variable {G : ℝ → ℝ} (a : Ledger G) {L M h τ k : ℝ}

def difference (i j : Pair L) := a.cost (meet i j) i - a.cost (meet i j) j

theorem signed (i j : Pair L) : a.Signed i j (a.difference i j) := by
  intro u hu hv
  rw [a.add (le_meet hu hv) (meet_left _ _), a.add (le_meet hu hv) (meet_right _ _),
    add_sub_add_left_eq_sub]
  rfl

/-- Only horizontal words are queried by the two local identities. -/
def correction (s : Speed 1 h τ k) (p : Path) : ℝ := by
  classical
  exact if hp : Straight p then
    let i := reindex (mul_one 2) rfl (s.guardedPair hp)
    a.difference i (flat i.val.length)
  else 0

private theorem signed_reindex {b : ℝ} (ha : b = 2) (hl : L = M)
    (i : Rails.GuardedPair b L) :
    a.Signed (reindex ha hl i) (flat (reindex ha hl i).val.length)
      (a.difference (reindex ha rfl i) (flat (reindex ha rfl i).val.length)) := by
  subst b M
  exact a.signed _ _

theorem original (s : Speed 1 h τ k) : a.Original s (a.correction s) := by
  intro w hw
  rw [correction, dite_eq_left (straight_pulses hw)]
  exact a.signed_reindex (mul_one 2) (duration_word h w) _

private theorem reindex_flat {b : ℝ} (ha : b = 2) (i : Rails.GuardedPair b L)
    (hf : ∀ x, i.val.g x = 0 ∧ i.val.k x = b) :
    reindex ha rfl i = flat i.val.length := by
  subst b
  refine Subtype.ext (UniqueCFT.Geometry.Pulse.Layer.eq_of_profiles ?_ ?_)
  · exact funext fun x => (hf x).1
  · funext x
    change 2 - i.val.k x = 2 - 2
    rw [(hf x).2]

theorem correction_flat (s : Speed 1 h τ k) (n : ℕ) : a.correction s (flats n) = 0 := by
  obtain ⟨_, hb, hc⟩ := trajectory_flats h τ k n
  have he := reindex_flat (mul_one 2) (s.guardedPair (straight_flats n))
    (fun x => s.profiles_flat (flats n) (x := x) (congrFun hb x) (congrFun hc x))
  rw [correction, dite_eq_left (straight_flats n)]
  dsimp only
  rw [he]
  exact sub_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Ledger
end
