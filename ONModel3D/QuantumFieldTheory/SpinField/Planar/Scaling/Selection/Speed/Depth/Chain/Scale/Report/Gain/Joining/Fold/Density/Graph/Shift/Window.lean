module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every subdiagram of a retained tone, with any logarithmically bounded offset, lies in the measured time window. The empty diagram is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


open Real (log)
open Meet.Weight (threshold)
variable {κ : Type} {l : Filter ℕ} {w J : ℕ → ℝ}

theorem log_breadth (F : Frame κ) (z : Flow.Family) :
    |log (Flow.breadth F.ratio.val z.2)| ≤ Time.height F z := by
  cases isEmpty_or_nonempty (Fin z.1) with
  | inl h =>
    have he : Flow.breadth F.ratio.val z.2 = 0 := le_antisymm
      (Flow.breadth_le le_rfl (fun i => isEmptyElim i) (fun i => isEmptyElim i))
      (Flow.breadth_nonneg _ _)
    rw [he,Real.log_zero,abs_zero]
    exact Time.height_nonneg F z
  | inr h =>
    obtain ⟨i⟩ := h
    refine abs_le.mpr ⟨(Real.le_log_iff_exp_le ?_).mpr ?_,
      (le_max_right _ _).trans (Time.height_root F z)⟩
    · exact (z.2 i).first_pos.trans_le (((z.2 i).first_le F.ratio_ge).trans
        (Flow.last_le_breadth _ _ _))
    exact (Time.low F z i).trans (((z.2 i).first_le F.ratio_ge).trans
      (Flow.last_le_breadth _ _ _))

theorem stamp_bound (F : Frame κ) (a : ℤ) (z : Flow.Family) :
    ((stamp F (a,z)).natAbs:ℝ) * log F.period ≤
      Time.height F z + (1+|(a:ℝ)|) * log F.period := by
  have h₁ : |(Flow.period F.ratio.val F.period z:ℝ)| * log F.period ≤
      |log (Flow.breadth F.ratio.val z.2)| + log F.period := by
    simpa only [Flow.Frame.octave,Flow.period,Nat.cast_zero,sub_zero,zero_add,one_mul] using
      Time.octave_cost F 0 (Flow.breadth F.ratio.val z.2)
  rw [Nat.cast_natAbs,Int.cast_abs,stamp,Int.cast_add]
  have h := mul_le_mul_of_nonneg_right
    (abs_add_le (Flow.period F.ratio.val F.period z:ℝ) (a:ℝ)) (Real.log_pos F.period_gt).le
  exact h.trans (by linarith only [h₁,log_breadth F z])

theorem window_stamp (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (F : Frame κ) (B C : ℝ) :
    ∀ᶠ s in l, ∀ (a : ℤ) (z : Flow.Family), |(a:ℝ)| ≤ C * window w s →
      Time.height F z ≤ B * window w s →
      ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by
  have ht := Real.log_pos F.period_gt
  obtain ⟨m,hm⟩ := exists_nat_ge ((B + (1+C)*log F.period) / log F.period)
  have h := (div_le_iff₀ ht).mp hm
  filter_upwards [(Contact.room hw hJ.nonneg hJ.room).graphs m,hw.large] with s hs hu a z ha hz
  apply le_of_mul_le_mul_right _ ht
  have h₁ := mul_le_mul_of_nonneg_right h (zero_le_one.trans hu)
  have h₂ := mul_le_mul_of_nonneg_right hs ht.le
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add hu ha) ht.le
  exact (stamp_bound F a z).trans (by linarith only [h₁,h₂,h₃,hz])

theorem window_below (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (F : Frame κ) (B C : ℝ) :
    ∀ᶠ s in l, ∀ (a : ℤ) (z : Flow.Family) (t : F.Tone), |(a:ℝ)| ≤ C * window w s →
      F.size t ≤ B * window w s → Flow.Room.Below F.ratio.val z t.val.val →
      ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by
  filter_upwards [window_stamp hw hJ F (Tree.scope F * B) C] with s hs a z t ha ht hb
  refine hs a z ha ((Time.height_mono hb).trans ((Time.height_tone t).trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (Tree.scope_pos F).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
