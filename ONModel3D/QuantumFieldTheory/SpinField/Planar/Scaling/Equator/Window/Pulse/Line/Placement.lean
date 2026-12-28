module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Boost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual row positions. The initial rectangles are contained in
the two flat exteriors. After the common boost, all earlier probes
and the retreated lower exterior lie outside each buffered target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Wedge Set

def position (D W d : ℝ) (i : ℕ) := margin D d + i * (W + gap D d)

structure Placement {L : ℝ} (u : Rail.Pair L) (D W d : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop where
  inside : ∀ i < n, 0 ≤ x i ∧ x i + W ≤ L
  spacing : ∀ i < n, ∀ j < i, x j + W + gap D d ≤ x i
  upper : ∀ i < n, develop (lineBox (x i) (-D) W D) ⊆ (Rail.flat u.val.length).val.upper
  lower : ∀ i < n, develop (lineBox (x i) 2 W D) ⊆ (Rail.flat u.val.length).val.lower
  project : ∀ i < n, probe D W d (x i) ⊆ develop (target D W d (x i))
  exterior : ∀ i < n, boost (factor d) '' u.val.lower ⊆ develop (outer D W d (x i))
  previous : ∀ i < n, ∀ j < i, probe D W d (x j) ⊆ develop (outer D W d (x i))

variable {D W d L : ℝ} {u : Rail.Pair L} {n : ℕ}

theorem placement (hD : 0 < D) (hW : 0 < W) (hd : 0 < d)
    (hflat : u ≤ Rail.flat u.val.length)
    (hdeep : ∀ y, 1 ≤ y → y ≤ L - 1 → 2 + depth d ≤ u.val.k y)
    (hn : n * (W + gap D d) + 2 * margin D d ≤ L) :
    Placement u D W d n (position D W d) := by
  have hg := gap_pos hD hd
  have hm := margin_pos hD hd
  have hp := add_pos hW hg
  have ha (i : ℕ) : margin D d ≤ position D W d i :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
  have hb (i : ℕ) (hi : i < n) : position D W d i + W ≤ L - margin D d := by
    have hl : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    unfold position
    linarith only [hn, hg, mul_le_mul_of_nonneg_right hl hp.le]
  have hs (i j : ℕ) (hj : j < i) : position D W d j + W + gap D d ≤ position D W d i := by
    have hl : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    unfold position
    linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  refine ⟨fun i hi => ⟨hm.le.trans (ha i), (hb i hi).trans (sub_le_self _ hm.le)⟩,
    fun i _ j hj => hs i j hj, ?_, ?_, fun i _ => projection hD hd W _,
    fun i hi => lower hd hflat hdeep (ha i) (hb i hi),
    fun i _ j hj => earlier hD hd (hs i j hj)⟩
  · intro i _
    change _ ⊆ (Rails.flat two_pos u.val.length).upper
    rw [Rails.flat_upper_plane]
    refine develop_mono fun z hz => ?_
    change z.im < 0
    linarith only [hz.2.2.2]
  · intro i _
    change _ ⊆ (Rails.flat two_pos u.val.length).lower
    rw [Rails.flat_lower_plane]
    exact develop_mono fun _ hz => hz.2.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
end
