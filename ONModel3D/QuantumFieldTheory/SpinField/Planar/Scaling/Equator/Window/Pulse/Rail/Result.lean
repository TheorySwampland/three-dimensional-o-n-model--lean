module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common local price on the original pulse rails suffices for the
short and long comparisons. For repeated words, only the geometry of
the original pair and the marked intervals enters. All intermediate
moves, clearances and terminal widths are constructed below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open Filter UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Path

variable {h ε K z : ℝ} {I : Path → ℝ} {G : ℝ → ℝ}
  {s : Speed 1 h (ε / 4) (1 - margin ε)} {a : Ledger G}

theorem pure_blocks (n k : ℕ) : Pure (blocks n k) :=
  pure_of_palindrome (reverse_blocks n k) (charge_blocks n k)

theorem block_time (h : ℝ) (n k : ℕ) : h * (blocks n k).length = 4 * h * n * k := by
  rw [length_blocks, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

def blockPair (s : Speed 1 h (ε / 4) (1 - margin ε)) (n k : ℕ) :
    Pair (4 * h * n * k) :=
  reindex rfl (block_time h n k) (pathPair s (pure_blocks n k))

/-- The physical data needed at positive even period sizes. The
marked intervals may change when the word is extended. -/
def BlockGeometry (s : Speed 1 h (ε / 4) (1 - margin ε)) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → 2 ≤ 4 * h * n → ∀ᶠ k : ℕ in atTop,
    Nonempty (Repeated (blockPair s n k).val (4 * h * n) ε (margin ε) (ε * h / 4))

private theorem reindex_signed {L M v : ℝ} {i : Pair L} (hl : L = M)
    (hf : a.Signed i (flat i.val.length) v) :
    a.Signed (reindex rfl hl i) (flat (reindex rfl hl i).val.length) v := by
  subst M
  exact hf

namespace Ledger.Original

theorem blocks_signed (f : a.Original s I) (n k : ℕ) :
    a.Signed (blockPair s n k) (flat (blockPair s n k).val.length) (I (pulses (blocks n k))) :=
  reindex_signed (block_time h n k) (f _ (pure_blocks n k))

theorem periods (f : a.Original s I) (g : BlockGeometry s)
    (hε : 0 < ε) (he : ε < 1 / 4) : a.Periods I h ε 1536 := by
  intro A D hA hD n hn hn' hT r hr
  let T := 4 * h * n
  let J := Layer.stop D T
  let δ := min A (ε * h / 4) / 2
  have hh := s.step
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : 2 * δ ≤ ε * h / 4 := by
    unfold δ
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact min_le_right _ _
  have hd : 2 * δ ≤ A := by
    unfold δ
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact min_le_left _ _
  obtain ⟨hp, hu⟩ := margin_bounds hε he
  obtain ⟨B, w⟩ := Schedule.choose (two_pos.trans_le hT) hp hu (r := r) hr J
  obtain ⟨t, b⟩ := Shoulder.choose hδ hp J
  refine ⟨t, 2 * (2 * (24 * Shoulder.reach B δ J) * height J), ?_⟩
  filter_upwards [g n hn hn' hT] with k hk
  obtain ⟨p⟩ := hk
  exact ⟨blockPair s n k, _, _, f.blocks_signed n k, Shoulder.extension p w b hε hD hm hd⟩

theorem expense (f : a.Original s I) (g : BlockGeometry s)
    (hε : 0 < ε) (he : ε < 1 / 4)
    (hg : ∀ r : ℤ, G (2 * 2 ^ r) ≤ K) (hl : a.Line z) :
    Expense I G z h ε 1536 K :=
  Ledger.expense (f.profiles hε he) s.step hε he le_rfl hg hl (f.periods g hε he)

end Ledger.Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
