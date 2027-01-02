module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Contact
import Mathlib.Tactic.Ring

/-! Bounded linear dependence of a reported contact on its genuine table of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare)
open Acceleration.Start
open Acceleration.Start.Local (budget Row)
open scoped Classical NNReal

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r B c t : ℝ} {X : Finset Site} {η θ : Wide}
    {d : ℕ} (δ : ℝ) (p : Contact.Setup F T u)
    (b : Contact.End F) (j : Fin d) (a : Wide) (w : Fiber F u r X)

theorem contact_summable (z : Table.Map (Contact.Index d)) :
    Summable (fun n => pointSum δ (p.layer b j a z le_rfl X r n) w) :=
  Slice.summable (fun n => point δ (p.layer b j a z le_rfl X r n))
    (Contact.Setup.sum_fee F T ‖z‖) w

theorem point_add (z y : Table.Map (Contact.Index d)) (n : ℕ) :
    pointSum δ (p.layer b j a (z+y) le_rfl X r n) w =
      pointSum δ (p.layer b j a z le_rfl X r n) w +
      pointSum δ (p.layer b j a y le_rfl X r n) w := by
  rw [pointSum,pointSum,pointSum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_add]
  apply congrArg
  simp only [Contact.PointRow.step,Contact.Setup.layer,Contact.Setup.point,
    Contact.factor,Contact.scalar]
  split
  · have he (i : Contact.Index d) :
        (z+y).val (Table.Label.of i) = z.val (Table.Label.of i) + y.val (Table.Label.of i) := rfl
    rw [he,mul_add,add_mul,add_div,add_smul]
  rw [add_zero]

theorem point_smul (v : ℝ) (z : Table.Map (Contact.Index d)) (n : ℕ) :
    pointSum δ (p.layer b j a (v • z) le_rfl X r n) w =
      v • pointSum δ (p.layer b j a z le_rfl X r n) w := by
  rw [pointSum,pointSum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  apply congrArg
  simp only [Contact.PointRow.step,Contact.Setup.layer,Contact.Setup.point,
    Contact.factor,Contact.scalar]
  split
  · have he (i : Contact.Index d) :
        (v • z).val (Table.Label.of i) = v * z.val (Table.Label.of i) := rfl
    rw [he,smul_smul]
    congr 1
    ring
  rw [smul_zero]

def linear : Table.Map (Contact.Index d) →ₗ[ℝ] N (Site × Fiber F u r X) where
  toFun z := (correction δ p b j a z le_rfl X r).run w
  map_add' z y :=
    (tsum_congr (point_add δ p b j a w z y)).trans
      ((contact_summable δ p b j a w z).tsum_add (contact_summable δ p b j a w y))
  map_smul' v z :=
    (tsum_congr (point_smul δ p b j a w v z)).trans
      ((contact_summable δ p b j a w z).tsum_const_smul v)

def operator : Table.Map (Contact.Index d) →L[ℝ] N (Site × Fiber F u r X) :=
  (linear δ p b j a w).mkContinuous (budget F X w.val * Contact.Setup.fee F T 1) fun z =>
    ((correction δ p b j a z le_rfl X r).bound w).trans_eq
      (by unfold Contact.Setup.fee; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
