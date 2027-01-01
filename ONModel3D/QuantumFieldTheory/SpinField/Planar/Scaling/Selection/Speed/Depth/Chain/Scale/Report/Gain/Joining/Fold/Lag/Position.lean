module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! The physical graph threshold covers the lag of the last arm and
one further shift at both visits. This uses only an upper bound for
the change of speed, so it also applies to measured displacement. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet
open Real (log)

variable {l : Filter ℕ} {w J : ℕ → ℝ}

theorem next_log (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) :
    ∀ᶠ s in l, window w s ≤ 2 * window w (s+1) := by
  obtain ⟨C,hC,h⟩ := hn.exists_pos
  have ht := Contact.shifted hw hJ le_rfl
  filter_upwards [hw.pos,ht.eventually hw.pos,ht.eventually
    (hw.window_top.eventually_ge_atTop (log C)),h.bound] with s hs hp he ha
  rw [Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hp.le] at ha
  have hl := Real.log_le_log hp ha
  rw [Real.log_mul hC.ne' hs.ne'] at hl
  unfold window at he ⊢
  linarith only [hl,he]

theorem lag_window (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (b k : ℕ) :
    ∀ᶠ s in l, ∀ i : ℕ, i ≤ depth w b s * k + 1 →
      (i:ℝ) ≤ Meet.Weight.threshold w J s ∧ (i:ℝ) ≤ Meet.Weight.threshold w J (s+1) := by
  have hr := Contact.room hw hJ.nonneg hJ.room
  have ht := Contact.shifted hw hJ le_rfl
  let a := (b+1)*k+1
  filter_upwards [hw.upper_depth b,hw.large,next_log hw hJ hn,hr.graphs a,
    ht.eventually (hr.graphs (a*2))] with s hs hl he h₀ h₁ i hi
  have h : (i:ℝ) ≤ a * window w s := by
    refine (Nat.cast_le.mpr hi).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have hu := add_le_add (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)) hl
    refine hu.trans_eq ?_
    unfold a
    push_cast
    ring
  exact ⟨h.trans h₀,h.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg a)).trans
    (by rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h₁; exact h₁))⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
