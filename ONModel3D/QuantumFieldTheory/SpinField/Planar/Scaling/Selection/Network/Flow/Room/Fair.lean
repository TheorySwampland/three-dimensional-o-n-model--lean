module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The discrete mass bounds for the two sums over points and seams are paid at coefficient one, without relying on the frame cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

open MeasureTheory
open scoped ENNReal

theorem count_kernel {f : ℕ → ℝ} (s : Finset ℕ) (hs : (s.card:ℝ) ≤ a)
    (hf : ∀ n, f n = 0 ∨ (n ∈ s ∧ f n = 1)) :
    ∫⁻ n, ‖f n‖ₑ ∂Measure.count ≤ ENNReal.ofReal a := by
  refine le_trans (b := ∫⁻ n, (s:Set ℕ).indicator (fun _ => (1:ℝ≥0∞)) n ∂Measure.count)
    (lintegral_mono fun n => ?_) ?_
  · rcases hf n with h|⟨hn,h⟩
    · rw [h,eNorm_zero]
      exact zero_le
    rw [h,eNorm_one,Set.indicator_of_mem (show n ∈ (s:Set ℕ) from hn)]
  rw [lintegral_indicator_const (Finset.measurableSet s),one_mul,Measure.count_apply_finset,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hs

theorem fair_seams (F : Frame κ) (w : Family) {r : ℕ} (i : Fin r) :
    Fair Measure.count Motor.seams
      (fun p => expense F.ratio.val p.1.2) 1 (w,i) := by
  unfold Fair
  rw [one_mul]
  refine count_kernel (markSet w) ?_ (fun m => ?_)
  · exact (Nat.cast_le.mpr (markSet_card w)).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (item_expense F.ratio.val w))
  by_cases hm : IsMark w m
  · exact Or.inr ⟨mem_markSet.mpr hm,ite_eq_left hm⟩
  exact Or.inl (ite_eq_right hm)

theorem fair_points (F : Frame κ) (w : Family) (s : Sphere) {r : ℕ} (i : Fin r) :
    Fair Measure.count Motor.points
      (fun p => expense F.ratio.val p.1.1.2) 1 ((w,s),i) := by
  unfold Fair
  rw [one_mul]
  refine count_kernel (Finset.range w.1) ?_ (fun m => ?_)
  · rw [Finset.card_range]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (item_expense F.ratio.val w)
  by_cases hm : IsPoint w m
  · exact Or.inr ⟨Finset.mem_range.mpr hm.1,ite_eq_left hm⟩
  exact Or.inl (ite_eq_right hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
