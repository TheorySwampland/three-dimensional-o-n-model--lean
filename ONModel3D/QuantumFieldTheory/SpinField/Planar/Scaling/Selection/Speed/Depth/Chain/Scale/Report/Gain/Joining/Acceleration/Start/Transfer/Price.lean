module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Arm

/-! Both appending an inward arm and erasing a provisional point have a uniform slot price. The compensated powers used by the bulk integral are included. -/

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

def shootCost (F : Frame κ) (T : Tuning κ) :=
  F.ratio.val^3 * Start.Contact.cost F (Start.Contact.width F) (Start.Contact.allowance F T)

theorem shootCost_pos (F : Frame κ) (T : Tuning κ) : 0 < shootCost F T :=
  mul_pos (pow_pos F.ratio.property _) (Start.Contact.cost_pos ..)

theorem shoot_price (hf : Fit F) (T : Tuning κ) (hq : q.2.val ≤ 1/2)
    (i : Fin F.ends.count) (n : ℕ) (w : Flow.Family) (a : Wide) :
    |F.swell n| * Slot.price F a.val (Flow.join w (shoot F i q n)) ≤
      shootCost F T * Slot.price F a.val (pad w q) := by
  have hb : 0 < F.ratio.val := F.ratio.property
  have hc : |F.swell n| ≤ 2^n * F.ratio.val^3 * (F.ratio.val^3)^n := by
    rw [Frame.swell,abs_of_pos (by positivity),pow_mul,pow_succ']
    exact (mul_assoc ..).ge
  have ht := Start.Contact.payment (shoot_loss hf T hq i n w) hc (by positivity) a
  have hp := shootCost_pos F T
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Slot.price_pos ..).le)
  have he : (2:ℝ)^n * (1/4)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact (le_of_eq (by unfold shootCost; ring)).trans (mul_le_of_le_one_left hp.le he)

def eraseCost (F : Frame κ) := Start.Contact.cost F 1 0

theorem eraseCost_pos (F : Frame κ) : 0 < eraseCost F := Start.Contact.cost_pos ..

theorem erase_price (F : Frame κ) (w : Flow.Family) (q : Flow.Sphere) (a : Wide) :
    Slot.price F a.val w ≤ eraseCost F * Slot.price F a.val (pad w q) := by
  have h : Bill.Loss 1 0 0 (Start.Contact.fixed F w) (Start.Contact.fixed F (pad w q)) := by
    refine ⟨show w.1 ≤ w.1+1+1 by omega,le_rfl,?_,?_⟩
    · change count (pad w q).2 + 0 ≤ count w.2 + 1
      rw [count_pad]
      omega
    change Slot.size F w ≤ Slot.size F (pad w q) + 0
    rw [Slot.size,Slot.size,count_pad,show ((pad w q).1:ℝ) = (w.1:ℝ)+1 by rw [pad_size,Nat.cast_add,Nat.cast_one]]
    linarith only [mul_le_mul_of_nonneg_left ((old_pad w q F.ratio.val).gap 2)
      (gapRate_pos F.ratio.val).le]
  have ht := Start.Contact.compare (h.fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)) a
  simpa only [abs_one,one_mul,Bill.limit,eraseCost,Start.Contact.cost] using ht

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
