module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Step
import Mathlib.Tactic.Linarith

/-! Between the two candidate scales at least one avoids
the vertical switch. Once the remaining length is much smaller
than the deleted ball, advance all the way to the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


def decay : ℝ := 999999/1000000

variable {q k : ℝ}

theorem decay_mem : decay ∈ Ioo (0:ℝ) 1 := by norm_num [decay]

theorem size_choice (hk : 0 < k) (a r : ℝ) :
    ∃ s ∈ Icc k (2*k), r+a ≤ 12*s ∨ 18*s ≤ r+a := by
  rcases le_total (18*k) (r+a) with h|h
  · exact ⟨k,⟨le_rfl,by linarith only [hk]⟩,.inr h⟩
  exact ⟨2*k,⟨by linarith only [hk],le_rfl⟩,.inl (by linarith only [h,hk])⟩

theorem advance_step (hp : p ∈ Chord.small) (he : |e| = 1) (ha : 0 ≤ a) (t : ℝ)
    (hq : q ∈ Ioc (0:ℝ) p) (hb : q ≤ 2000000*b) :
    ∃ s : ℝ, Step p t e a (p-q) (p-decay*q) s ∧ 24*s ≤ 1000000*b := by
  obtain ⟨s,hs,hr⟩ := size_choice (show 0 < q/1000000 from div_pos hq.1 (by norm_num)) a (p-q)
  have hl := sub_nonneg.mpr hq.2
  refine ⟨s,⟨⟨hp,pivot_im _ _,?_,?_,?_,?_⟩,he,ha,hl,?_,?_,hr,.inl ?_⟩,?_⟩
  · rw [pivot_norm he hl]
    exact sub_le_self _ hq.1.le
  · rw [pivot_norm he hl]
    linarith only [hs.1]
  · linarith only [hq.1,hs.1]
  · linarith only [hq.1,hq.2,hs.2]
  · unfold decay
    linarith only [hq.1]
  · unfold decay
    linarith only [hs.1]
  · linarith only [hs.2,hq.1]
  linarith only [hs.2,hb,hq.1]

theorem last_step (hp : p ∈ Chord.small) (he : |e| = 1) (ha : 0 ≤ a)
    (hq : q ∈ Ioc (0:ℝ) (p/1000000)) (hb : q ≤ 2*b) (ht : 100*q ≤ t) :
    ∃ s : ℝ, Step p t e a (p-q) p s ∧ 24*s ≤ 1000000*b := by
  obtain ⟨s,hs,hr⟩ := size_choice hq.1 a (p-q)
  have hl : 0 ≤ p-q := by linarith only [hq.2,hq.1]
  refine ⟨s,⟨⟨hp,pivot_im _ _,?_,?_,hq.1.trans_le hs.1,?_⟩,he,ha,hl,
    sub_le_self _ hq.1.le,?_,hr,.inr ⟨?_,?_⟩⟩,?_⟩
  · rw [pivot_norm he hl]
    exact sub_le_self _ hq.1.le
  · rw [pivot_norm he hl]
    linarith only [hs.1,hq.1]
  · linarith only [hq.2,hq.1,hs.2]
  · linarith only [hs.1]
  · linarith only [hs.1]
  · linarith only [hs.2,ht,hq.1]
  linarith only [hs.2,hb,hq.1]

def remainder (q : ℝ) (n : ℕ) := decay^n*q

theorem rem_pos (hq : 0 < q) (n : ℕ) : 0 < remainder q n :=
  mul_pos (pow_pos decay_mem.1 _) hq

theorem rem_le (hq : 0 ≤ q) (n : ℕ) : remainder q n ≤ q :=
  mul_le_of_le_one_left hq (pow_le_one₀ decay_mem.1.le decay_mem.2.le)

theorem rem_succ (q : ℝ) (n : ℕ) : remainder q (n+1) = decay*remainder q n := by
  rw [remainder,remainder,pow_succ',mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
