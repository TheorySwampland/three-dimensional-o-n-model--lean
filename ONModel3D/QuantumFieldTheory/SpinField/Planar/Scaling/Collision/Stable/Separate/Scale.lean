module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! The full table of inequalities is preserved by multiplying each
positive or negative label by its own nonnegative real coefficient.
Repeated labels are counted with their actual multiplicities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Removal (mark)

variable {I : Type} {F : Data I}

theorem Result.scale (h : Result F) (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Result (scaled F r s) where
  symmetric := h.symmetric.scale r s
  halfPlane := h.halfPlane.scale r s (fun i _ => hr i) (fun i _ => hs i)
  edge a b p n := (h.edge a b p n).scale r s hr hs
  nonneg p n := by
    rw [scaled,Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg (prod_weights hr p) (prod_weights hs n)) (h.nonneg p n)
  vacuum := by simp [scaled,h.vacuum]
  remove a p n := by
    have hc := mul_nonneg (mul_nonneg (hr a) (prod_weights hr p)) (prod_weights hs n)
    simp only [scaled,Complex.re_ofReal_mul,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    refine (mul_le_mul_of_nonneg_left (h.remove _ _ _) hc).trans_eq ?_
    rw [mark,mark,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (n.map s).prod = s (n.get i) * ((n.eraseIdx i.val).map s).prod :=
      ((List.getElem_cons_eraseIdx_perm i.isLt).map s).prod_eq.symm
    rw [hi]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
