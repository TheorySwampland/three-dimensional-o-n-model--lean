module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Scale

/-! A disconnected arm carries only its own intrinsic cost. Its estimate is uniform in the position and opening scale. -/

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

def loneCost (F : Frame κ) :=
  Bill.limit F.ratio.val F.cost (F.ratio.val^3) (armCost F (capSize F)+2) (1+capSize F+3+1)

theorem loneCost_pos (F : Frame κ) : 0 < loneCost F :=
  mul_pos (mul_pos (pow_pos F.ratio.property _) (Bill.multiplier_pos F.ratio.property _ _))
    (Real.exp_pos _)

theorem lone (hf : Fit F) (q : Flow.Sphere) (i : Fin F.ends.count) (n : ℕ) (a : Wide) :
    |F.swell n| * price F true a (shoot F i q n) ≤ loneCost F := by
  have he := vacuum ((fits_inner hf i).arm hf (inner_size F i) Flow.vacant q n)
  have hp : Bill.Paid F.ratio.val F.cost (loneCost F) (F.swell n)
      (bill F.ratio.val (shoot F i q n)) emptyBill :=
    he.internal F.ratio_ge F.cost_pos (Bill.arm_bound F.ratio_ge n)
      (pow_nonneg F.ratio.property.le _)
  let v := shoot F i q n
  have ht : Weight.Pays (F.diagram.pull (fun _ : Unit => v) measurable_const)
      Weight.one (fun _ => F.swell n) (loneCost F) () := by
    change |F.swell n| * F.diagram.amp v * Real.exp (max 0 (F.diagram.size v - 0)) ≤
      loneCost F * 1
    have hh : emptyBill.amp F.ratio.val F.cost = 1 := by simp [Bill.amp,emptyBill]
    rw [← hh]
    exact hp
  have hl := ht.level a
  rw [Weight.one_level,mul_one] at hl
  exact hl

theorem product_price (hf : Fit F) (q : Flow.Sphere) (i : Fin F.ends.count)
    (n : ℕ) (w : Flow.Family) (a : Wide) :
    |F.swell n| * (Slot.price F a.val w * price F true a (shoot F i q n)) ≤
      loneCost F * eraseCost F * Slot.price F a.val (pad w q) := by
  rw [mul_left_comm,mul_comm (Slot.price ..),mul_assoc (loneCost F)]
  exact mul_le_mul (lone hf q i n a) (erase_price F w q a) (Slot.price_pos ..).le
    (loneCost_pos F).le

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
