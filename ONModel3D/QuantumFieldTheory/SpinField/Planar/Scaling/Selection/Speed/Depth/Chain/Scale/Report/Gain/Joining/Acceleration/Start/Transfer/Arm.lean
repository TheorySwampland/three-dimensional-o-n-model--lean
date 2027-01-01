module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Expense

/-! Replacing the provisional point by an inward arm uses its allotted marks at fixed cutoff, even if the padded word itself was not legal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

def shoot (F : Frame κ) (i : Fin F.ends.count) (q : Flow.Sphere) (n : ℕ) :=
  Flow.arm F.ratio F.ends.unit (F.ends.inner i) q n

theorem shoot_eq (F : Frame κ) (T : Tuning κ) (i : Fin F.ends.count)
    (q : Flow.Sphere) (n : ℕ) :
    shoot F i q n = Start.Contact.segment F T (.inr i) q n := arm_eq ..

theorem shoot_gap (hf : Fit F) (T : Tuning κ) (hq : q.2.val ≤ 1/2)
    (i : Fin F.ends.count) (n : ℕ) (w : Flow.Family) :
    gaps (Flow.join w (shoot F i q n)).2 2 ≤
      gaps (pad w q).2 2 + Volume.unitVolume * (n * Real.log F.ratio.val + 3) + Start.Contact.toll F T := by
  have he : socket ((pad w q).2 (tip w)) = q := by rw [tip_eq]; rfl
  have hl : ((pad w q).2 (tip w)).first ≤ 1/2 := by rw [tip_eq]; exact hq
  have ht := Start.Contact.first_gap (w := pad w q) F (tip w) n hl
  rw [he] at ht
  let s := bottom F.ratio q n
  let v := Start.Contact.segment F T (.inr i) q n
  have hv := ((old_pad w q F.ratio.val).trans
    ((old_pad (pad w q) s _).trans (Below.left _ _ v))).join (Below.right _ _ _)
  rw [shoot_eq F T]
  exact (hv.gap 2).trans ((Start.Contact.last_gap hf T (.inr i) q n hq (pad w q)).trans
    (add_le_add ht le_rfl))

theorem shoot_loss (hf : Fit F) (T : Tuning κ) (hq : q.2.val ≤ 1/2)
    (i : Fin F.ends.count) (n : ℕ) (w : Flow.Family) :
    Bill.Loss (Start.Contact.width F) n (Start.Contact.allowance F T+n*2)
      (Start.Contact.fixed F (Flow.join w (shoot F i q n))) (Start.Contact.fixed F (pad w q)) := by
  have hh : (shoot F i q n).1 ≤ Start.Contact.width F := by
    rw [shoot_eq F T]
    exact Start.Contact.segment_card hf T (.inr i) q n
  have hm : count (shoot F i q n).2 = n := by
    rw [shoot_eq F T]
    exact Start.Contact.segment_count hf T (.inr i) q n
  have hc : count (Flow.join w (shoot F i q n)).2 = count (pad w q).2 + n := by
    rw [count_join,count_pad,hm]
  have hd : (Flow.join w (shoot F i q n)).1 ≤ (pad w q).1 + Start.Contact.width F :=
    Nat.add_le_add (Nat.le_succ _) hh
  refine ⟨hd,?_,hc.ge.trans (Nat.le_add_right ..),?_⟩
  · change w.1 + 1 ≤ w.1 + (shoot F i q n).1 + Start.Contact.width F
    unfold Start.Contact.width
    omega
  have hi := Nat.cast_le (α := ℝ) |>.mpr hd
  have hg := mul_le_mul_of_nonneg_left (shoot_gap hf T hq i n w) (gapRate_pos F.ratio.val).le
  have hr := mul_le_mul_of_nonneg_right (log_budget F.ratio_ge) (Nat.cast_nonneg n (α := ℝ))
  simp only [Start.Contact.fixed,Slot.size,Start.Contact.allowance,hc,Nat.cast_add]
  rw [Nat.cast_add] at hi
  linarith only [hi,hg,hr]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
