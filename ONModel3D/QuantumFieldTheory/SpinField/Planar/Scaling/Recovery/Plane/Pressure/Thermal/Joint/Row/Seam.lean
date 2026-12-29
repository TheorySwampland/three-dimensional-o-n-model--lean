module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Definition
import Mathlib.Logic.Equiv.Bool

/-! The row labels count each horizontal seam bond once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board (Double)
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

theorem seam (d a y : ℕ+) (n : ℕ) (x : World d a y → Angular.Bits n) :
    Kernel.vertical betaChi (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
        (x ∘ right d a y ∘ pin a y ∘ mate y) =
      (∏ t : Bool, ∏ z, Double.bond n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z)))) *
      (∏ t : Bool, ∏ z, Double.bond n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z)))) := by
  let bondAt (p : Rim y) :=
    Double.bond n (x (left d a y (pin d y p))) (x (right d a y (pin a y (mate y p))))
  let across (t : Bool) (z : ZMod y.val) :=
    Double.bond n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z)))
  have portZero (t : Bool) (z : ZMod y.val) : bondAt (t,0,z) = across (!t) z := by
    unfold bondAt across
    simp only [Bool.not_not]
    exact Double.bond_comm n _ _
  have portOne (t : Bool) (z : ZMod y.val) :
      bondAt (t,1,z) = Double.bond n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z))) := rfl
  change (∏ p, bondAt p) = _
  calc
    (∏ p, bondAt p) = ∏ t : Bool, ∏ j : Fin 2, ∏ z : ZMod y.val, bondAt (t,j,z) := by
      simp only [Fintype.prod_prod_type]
    _ = (∏ t : Bool, ∏ z : ZMod y.val, across (!t) z) *
        (∏ t : Bool, ∏ z, Double.bond n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z)))) := by
      rw [Finset.prod_comm, Fin.prod_univ_two]
      simp only [portZero, portOne]
    _ = _ := by
      rw [mul_comm]
      exact congrArg (_ * ·) (Equiv.prod_comp Equiv.boolNot (fun t => ∏ z, across t z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
