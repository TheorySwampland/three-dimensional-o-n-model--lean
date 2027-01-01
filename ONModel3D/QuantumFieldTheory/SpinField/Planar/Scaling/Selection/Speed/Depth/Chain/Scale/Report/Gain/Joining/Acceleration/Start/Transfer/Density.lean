module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Radius

/-! The bulk density includes the auxiliary ball and the cubic Jacobian. An extra measurable restriction can be imposed at the actual insertion point. -/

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

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

def point (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide) (w : Flow.Family) (y : Space) :
    Place := (a,w,ball F T b w y)

def mass (F : Frame κ) (T : Tuning κ) (b : ℝ) (w : Flow.Family) (y : Space) :=
  ((ball F T b w y).2.val^3)⁻¹

def weight (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide)
    (E : Set (Flow.Family × Space)) (w : Flow.Family) (y : Space) :=
  (domain F T ∩ E).indicator (fun v =>
    mass F T b v.1 v.2 * (carry F false (point F T b a v.1 v.2) /
      Slot.price F a.val v.1)) (w,y)

def charge (F : Frame κ) (T : Tuning κ) (b : ℝ) :=
  (bound F T * F.period)^3 * cost F T b

theorem charge_pos (F : Frame κ) (T : Tuning κ) (b : ℝ) : 0 < charge F T b :=
  mul_pos (pow_pos (mul_pos (one_pos.trans_le (bound_one F T)) F.period_pos) _) (cost_pos ..)

theorem measurable_point (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide) :
    Measurable (fun p : Flow.Family × Space => point F T b a p.1 p.2) :=
  measurable_const.prodMk (measurable_fst.prodMk (measurable_ball F T b))

theorem measurable_weight (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide)
    {E : Set (Flow.Family × Space)} (hE : MeasurableSet E) :
    Measurable (fun p : Flow.Family × Space => weight F T b a E p.1 p.2) :=
  ((((measurable_subtypeVal.comp (measurable_ball F T b).snd).pow_const 3).inv).mul
    (((measurable_carry F false).comp (measurable_point ..)).div
      ((Slot.measurable_price F a.val).comp measurable_fst))).indicator
        ((measurable_domain ..).inter hE)

theorem major (h : Size F u r b) (T : Tuning κ) (a : Wide)
    (E : Set (Flow.Family × Space)) (w : Flow.Family) (y : Space) :
    |weight F T b a E w y| ≤ Local.inverse b w y * charge F T b := by
  by_cases he : (w,y) ∈ domain F T ∩ E
  · rw [weight,indicator_of_mem he,mass,abs_of_pos (mul_pos
      (inv_pos.mpr (pow_pos (ball F T b w y).2.property _))
        (div_pos (carry_pos ..) (Slot.price_pos ..))),charge,← mul_assoc]
    exact mul_le_mul (Local.cubic F (bound_one F T) h.positive w y)
      ((div_le_iff₀ (Slot.price_pos F a.val w)).mpr (anchor_price h T w y a))
      (div_pos (carry_pos ..) (Slot.price_pos ..)).le
      (mul_nonneg (Local.inverse_nonneg h.positive ..)
        (pow_pos (mul_pos (one_pos.trans_le (bound_one F T)) F.period_pos) _).le)
  rw [weight,indicator_of_notMem he,abs_zero]
  exact mul_nonneg (Local.inverse_nonneg h.positive ..) (charge_pos ..).le

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
