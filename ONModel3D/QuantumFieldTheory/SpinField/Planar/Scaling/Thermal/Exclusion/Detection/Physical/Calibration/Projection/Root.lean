module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast

/-! The exterior multiples of the product root are fixed points
of the projection onto the conditional column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Critical (Spacing)
open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Law (root bits Words)
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Hole (Reading)
open Annulus (hole_ring)
open scoped Classical

variable (a : ℕ → Spacing) {X Y : Set ℂ}

private theorem row_one (p : Index) (v : Wave.Layer p) :
    Law.row (fun _ _ => 1) p v = v := by
  refine PiLp.ext fun w => ?_
  rw [Law.row_apply,Complex.ofReal_one,one_mul]

private theorem mean_one (p : Index) (w : Words p) :
    average a X Y (fun _ _ => 1) p w = 1 := by
  refine Eq.trans ?_ (Product.Reset.normal a X Y p w)
  unfold average
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_one]
  exact if_congr eq_comm rfl rfl

theorem fixed_root (V : Ultrafilter Index) (hd : Disjoint X Y) :
    Ultra.operator V (reset a X (X ∪ Y)ᶜ (hole_ring X Y)) (Ultra.vector V (root a X Y hd)) =
      Ultra.vector V (root a X Y hd) := by
  rw [Ultra.operator_vector]
  apply Ultra.vector_eq
  refine .of_forall fun p => PiLp.ext fun w => ?_
  have h := Annulus.row_reset a p hd (hole_ring X Y) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ => rfl) w
  rw [row_one,row_one,row_one,Law.row_apply,mean_one,Complex.ofReal_one,one_mul] at h
  exact h

theorem fixed_outside {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    (hd : Disjoint X Y) {c : ℕ → Reading}
    (hc : ∀ᶠ i in U, ∀ k ∈ (c i).s, Contact.planePosition (a i) k.1 ∉ X) :
    Ultra.operator V (reset a X (X ∪ Y)ᶜ (hole_ring X Y))
      (Magnetic.op V c (Ultra.vector V (root a X Y hd))) =
      Magnetic.op V c (Ultra.vector V (root a X Y hd)) := by
  rw [Magnetic.op,← mul_apply_eq_comp,
    ← (reset_commute a X (X ∪ Y)ᶜ (hole_ring X Y) hv hc).eq,mul_apply_eq_comp,fixed_root]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
