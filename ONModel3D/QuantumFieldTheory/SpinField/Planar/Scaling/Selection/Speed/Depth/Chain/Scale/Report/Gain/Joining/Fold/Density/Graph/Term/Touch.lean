module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unit on every touching point is selected before changing the diagram. Its relative clock is thus controlled by the original extent, and the refined diagram adds only the fixed logarithmic cost of the finer unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning)
open Flow.Room (Below tag seed)
open QFTInfra.Foundation (Point radius)
open Time (extent height Fits Enclosed fixedCost)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled}
    {w v : Flow.Family} {q : Sphere} {R : ℝ} {x y : Point 2}

theorem measurable_touched (F : Frame κ) : Measurable (touched F) :=
  Flow.measurable_sift (Flow.measurableSet_touches _)

theorem measurable_unitTime (F : Frame κ) (n : ℕ) : Measurable (fun p => unitTime F p n) :=
  (F.measurable_octave.comp (Flow.Item.measurable_first.comp
    ((Flow.measurable_slot (Nat.pair n 0)).comp (measurable_touched F)))).sub measurable_const

theorem touch_cost (F : Frame κ) (p : Hulled) (n : ℕ) :
    |log (Flow.slot (touched F p) (Nat.pair n 0)).first| ≤ extent F p := by
  rw [Flow.slot]
  split
  · rename_i h
    let i : Fin (touched F p).1 := ⟨_,h⟩
    let j := Flow.Room.back (Flow.Touches F.protect) p.2 p.1 i
    change |log (p.1.2 j).first| ≤ _
    have he := Time.enclosed_pad F p.1 p.2 j
    exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (p.1.2 j).first_pos).mpr he.2.1,
      (Real.log_le_iff_le_exp (p.1.2 j).first_pos).mpr ((Flow.Item.first_le F.ratio_ge _).trans
        he.2.2)⟩
  change |log 1| ≤ _
  rw [Real.log_one,abs_zero]
  exact Time.height_nonneg _ _

theorem unit_cost (F : Frame κ) (a : ℤ) (p : Hulled) (n : ℕ) :
    |((a + unitTime F p n:ℤ):ℝ)| * log F.period ≤
      |(F.octave F.ends.unit.val:ℝ)| * log F.period + extent F p +
        (1+|(a:ℝ)|)*log F.period := by
  let r := (Flow.slot (touched F p) (Nat.pair n 0)).first
  have ht := Time.octave_cost F 0 r
  rw [Nat.cast_zero,sub_zero,Nat.cast_zero,zero_add,one_mul] at ht
  have hb := ht.trans (add_le_add (touch_cost F p n) le_rfl)
  change |((a + (F.octave r - F.octave F.ends.unit.val):ℤ):ℝ)| * _ ≤ _
  rw [Int.cast_add,Int.cast_sub]
  have hl := Real.log_pos F.period_gt
  refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add le_rfl (abs_sub _ _))) hl.le).trans ?_
  linarith only [hb]

theorem finer_low (F : Frame κ) (m : ℕ) (q : Sphere) (i : Flow.Item) :
    (F.finer m).val * i.first ≤ (Flow.yield F.protect (F.finer m) q i).first := by
  have h := mul_le_of_le_one_left i.first_pos.le (F.finer_le m)
  rw [Flow.yield]
  split
  · cases i
    · exact le_rfl
    exact h
  exact h

theorem altered_extent (F : Frame κ) (m : ℕ) (p : Hulled) :
    extent F (altered F m p) ≤ log 2 + (-log (F.finer m).val) + extent F p := by
  let c := -log (F.finer m).val
  let R := extent F p
  have hc : 0 ≤ c := neg_nonneg.mpr
    (Real.log_nonpos (F.finer m).property.le (F.finer_le m))
  have hh := (Time.fits_pad F p.1 p.2).mono (le_add_of_nonneg_left hc)
  have he : Enclosed F (c+R) p.2.1 (altered F m p).1 := by
    intro i
    have hv := Time.enclosed_pad F p.1 p.2
    have hb := hv.mono (le_add_of_nonneg_left hc) i
    change radius (p.2.1 - (Flow.yield _ _ _ (p.1.2 i)).center) ≤ _ ∧ _
    rw [Flow.Room.yield_center]
    refine ⟨hb.1,?_,(Flow.Room.yield_last (F.finer_le m) _ _ _ _).trans hb.2.2⟩
    refine le_trans ?_ (finer_low F m p.2 (p.1.2 i))
    rw [show -(c+R) = log (F.finer m).val + -R by unfold c; ring,
      Real.exp_add,Real.exp_log (F.finer m).property]
    exact mul_le_mul_of_nonneg_left (hv i).2.1 (F.finer m).property.le
  rw [add_assoc]
  exact (he.pad hh).bound hh.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
