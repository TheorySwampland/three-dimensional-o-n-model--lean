module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer

/-! Reversing the longitudinal bond labels on one side preserves the
flat transfer itself, so the reflected layer has the same thermal traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance (reflected)
open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem strip_half (m L : ℕ+) (n : ℕ) (u : Flat.Layer n (2*m) L) :
    Kernel.half betaChi (Angular.canonical n) ((strip m L).step 0) ((strip m L).step 1) u =
      Kernel.half betaChi (Angular.canonical n) (·+(1,0)) (·+(0,1)) u := by
  let X := Flat.Section (2*m) L
  let e : Equiv.Perm X :=
    Equiv.prodCongrRight fun p => if m.val ≤ p.val then Equiv.addRight (-1) else Equiv.refl _
  have h0 : (strip m L).step 0 = (·+(1,0)) := by
    funext x
    change (x.1+1,x.2) = (x.1+1,x.2+0)
    rw [add_zero]
  simp only [Kernel.half, h0, Finset.prod_mul_distrib]
  congr 1
  refine Fintype.prod_equiv e _ _ fun x => ?_
  by_cases hx : m.val ≤ x.1.val
  · have he : e x = (x.1,x.2-1) := by
      change (x.1,(if m.val ≤ x.1.val then Equiv.addRight (-1) else Equiv.refl _) x.2) = _
      rw [ite_eq_left hx]
      exact Prod.ext rfl (sub_eq_add_neg _ _).symm
    have hs : (strip m L).step 1 x = (x.1,x.2-1) := by
      change (x.1,if decide (m.val≤x.1.val) then x.2-1 else x.2+1) = _
      rw [decide_eq_true hx]
      rfl
    rw [hs,he]
    have ht : ((x.1,x.2-1):X)+(0,1) = x := by
      exact Prod.ext (add_zero _) (sub_add_cancel _ _)
    rw [ht, Kernel.bond, Kernel.bond, real_inner_comm]
  · have he : e x = x := by
      change (x.1,(if m.val ≤ x.1.val then Equiv.addRight (-1) else Equiv.refl _) x.2) = _
      rw [ite_eq_right hx]
      rfl
    have hs : (strip m L).step 1 x = x+(0,1) := by
      change (x.1,if decide (m.val≤x.1.val) then x.2-1 else x.2+1) = _
      rw [decide_eq_false hx]
      exact Prod.ext (add_zero _).symm rfl
    rw [he,hs]

theorem strip_transfer (m L : ℕ+) (n : ℕ) :
    Matrix.transfer n ((strip m L).step 0) ((strip m L).step 1) = Flat.layer n (2*m) L := by
  unfold Matrix.transfer Flat.layer Kernel.complexTransfer
  congr 1
  ext u v
  simp only [Kernel.transfer,strip_half]

theorem strip_pos (m L : ℕ+) (n : ℕ) :
    (reflected ((strip m L).layer n)).PosSemidef :=
  ((strip m L).transfer_data n).1

theorem strip_norm (m L : ℕ+) (n : ℕ) :
    ‖reflected ((strip m L).layer n)‖ = ‖Flat.layer n (2*m) L‖ :=
  ((strip m L).transfer_data n).2.1.trans (congrArg norm (strip_transfer m L n))

theorem strip_trace (m L : ℕ+) (n : ℕ) (t : ℕ+) :
    ((reflected ((strip m L).layer n))^t.val).trace = Flat.Z n t (2*m) L := by
  rw [((strip m L).transfer_data n).2.2 t, Matrix.Z, strip_transfer, Flat.trace_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
