module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Partition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge a cap at the fixed cutoff and pay for both uncapped pieces by the original localized diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Start.Contact (fixed)
open Real (log)

def extra (F : Frame κ) (k : ℕ) (d : ℝ) :=
  (k:ℝ)+1 + gapRate F.ratio.val * (k * (unitVolume * (log (1/d)+3)))

def split (F : Frame κ) := 3 + gapRate F.ratio.val * (8*unitVolume*log 32)

theorem partition (h : Divide F.ratio.val s d v u w) (hs : 8*s.2.val ≤ 2) :
    Bill.Loss 3 0 (split F) (bill F.ratio.val (pad v (wide s)) + fixed F (pad u (wide s)))
      (fixed F w) := by
  have h₁ := h.more
  have h₂ := h.less
  have h₃ := h.marks
  have hm : (v.1:ℝ) + u.1 ≤ w.1 + 1 := by exact_mod_cast h₁
  have hc : (count v.2:ℝ) + count u.2 + 1 = count w.2 := by exact_mod_cast h₃
  constructor
  · change (v.1+1)+(u.1+1) ≤ w.1+3
    omega
  · change w.1 ≤ (v.1+1)+(u.1+1)+3
    omega
  · change count w.2 + 0 ≤ count (pad v (wide s)).2 + count (pad u (wide s)).2 + 3
    rw [count_pad,count_pad]
    omega
  change expense F.ratio.val (pad v (wide s)).2 + Slot.size F (pad u (wide s)) ≤
    Slot.size F w + split F
  rw [expense,Fintype.card_fin,Slot.size,Slot.size,split,count_pad,count_pad]
  have hv : ((pad v (wide s)).1:ℝ) = v.1 + 1 := by rw [pad_size]; push_cast; rfl
  have hu : ((pad u (wide s)).1:ℝ) = u.1 + 1 := by rw [pad_size]; push_cast; rfl
  rw [hv,hu]
  linarith only [hm,hc,mul_le_mul_of_nonneg_left (pad_gap h hs) (gapRate_pos F.ratio.val).le]

theorem replace_gap (h : Cluster F.ratio.val k 1 d s v) (hs : s.2.val ≤ 2) (w : Flow.Family) :
    gaps (join w v).2 2 ≤ gaps (pad w s).2 2 +
      k * (unitVolume * (log (1/d)+3)) := by
  have hb : Below F.ratio.val (join w v) (join (pad w s) v) :=
    ((old_pad w s _).trans (Below.left _ _ _)).join (Below.right _ _ _)
  refine (hb.gap 2).trans ?_
  have hr := mul_pos h.low s.2.property
  have he : s.2.val / (d*s.2.val) = 1/d := by
    have hd := h.low
    have hp : 0 < s.2.val := s.2.property
    field_simp
  have hi (j : Fin v.1) : radius ((v.2 j).center-((pad w s).2 (tip w)).center) ≤ s.2.val := by
    rw [tip_eq]
    exact (h.center j).trans_eq (one_mul _)
  have hl := append_gap (w := pad w s) (tip w) hi (by rw [tip_eq]; exact le_rfl)
    hr h.first (mul_le_of_le_one_left s.2.property.le h.ratio) hs
  rw [he] at hl
  have ht := Real.log_nonneg ((le_div_iff₀ h.low).mpr ((one_mul d).le.trans h.ratio))
  have hu := unitVolume_pos
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h.size) (by positivity)))

theorem replace_loss (h : Cluster F.ratio.val k 1 d s v) (hs : s.2.val ≤ 2) (w : Flow.Family) :
    Bill.Loss (1+k) 0 (extra F k d) (fixed F (join w v)) (fixed F (pad w s)) := by
  have hz := h.size
  constructor
  · change w.1 + v.1 ≤ w.1 + 1 + (1+k)
    omega
  · change w.1 + 1 ≤ w.1 + v.1 + (1+k)
    omega
  · change count (pad w s).2 + 0 ≤ count (join w v).2 + (1+k)
    rw [count_pad,count_join]
    omega
  change Slot.size F (join w v) ≤ Slot.size F (pad w s) + extra F k d
  rw [Slot.size,Slot.size,count_pad,count_join,h.count,extra]
  rw [show ((join w v).1:ℝ) = ((w.1 + v.1:ℕ):ℝ) from rfl,
    show ((pad w s).1:ℝ) = ((w.1 + 1:ℕ):ℝ) from rfl]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (replace_gap h hs w) (gapRate_pos F.ratio.val).le,
    show (v.1:ℝ) ≤ k from Nat.cast_le.mpr hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
