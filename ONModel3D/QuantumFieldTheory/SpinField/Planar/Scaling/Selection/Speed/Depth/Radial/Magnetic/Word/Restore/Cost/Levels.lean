module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Layer
import Mathlib.Tactic.Positivity

/-! Combine the disjoint scale intervals by monotonicity and count each first-coordinate fiber once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

variable [Fintype I] {b : ℕ → ℝ}

theorem levels (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1))
    (hc : 0 < c) (hR : ∀ i, 0 < R i)
    (hn : ∀ w ∈ T, Close z R c (b w.1) w.2) (n : ℕ) :
    (∑ j ∈ range (n+1), ((T.filter fun w => w.1 = j).card:ℝ) * credit c) ≤
      omega z R (2*(c*b n)) := by
  have hs (j : ℕ) := layer (hb j) hc hR (z := z) (j := j)
    (T := T.filter fun w => w.1 = j) (fun _ hw => (mem_filter.mp hw).2) (by
      intro w hw
      obtain ⟨hw,hj⟩ := mem_filter.mp hw
      rw [← hj]
      exact hn w hw)
  induction n with
  | zero =>
    rw [sum_range_one]
    exact (le_add_of_nonneg_left (Network.Volume.nonneg ..)).trans (hs 0)
  | succ n ih =>
    rw [sum_range_succ]
    have hl : 2*(c*b n) ≤ c*b (n+1) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hr n) hc.le
    exact (add_le_add (ih.trans (Network.Flow.omega_mono hR hl)) le_rfl).trans (hs (n+1))

theorem count (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1))
    (hc : 0 < c) (hR : ∀ i, 0 < R i)
    (hn : ∀ w ∈ T, Close z R c (b w.1) w.2) (hD : ∀ w ∈ T, b w.1 ≤ D) :
    T.card * credit c ≤ omega z R (2*(c*D)) := by
  rcases T.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact Network.Volume.nonneg ..
  let S := T.image Prod.fst
  have hs : S.Nonempty := he.image _
  let n := S.max' hs
  have hmax : b n ≤ D := by
    obtain ⟨w,hw,hj⟩ := mem_image.mp (S.max'_mem hs)
    exact (congrArg b hj).symm.trans_le (hD w hw)
  have hu : Set.MapsTo Prod.fst (T : Set (ℕ × Site)) (↑(range (n+1)) : Set ℕ) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (le_max' S _ (mem_image_of_mem _ hw)))
  rw [card_eq_sum_card_fiberwise hu,Nat.cast_sum,sum_mul]
  exact (levels hb hr hc hR hn n).trans (Network.Flow.omega_mono hR
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax hc.le) zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
