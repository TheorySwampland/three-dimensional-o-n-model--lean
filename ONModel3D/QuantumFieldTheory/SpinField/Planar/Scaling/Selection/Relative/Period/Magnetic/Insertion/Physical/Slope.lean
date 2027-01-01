module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Inverse

/-! Differentiate the right inverse of a square pairing in a real arc
and retain the negative derivative for the seam coefficient. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open UniqueCFT.Rigidity.Arc (Jet)
open scoped Matrix Classical

variable {κ : Type} [Fintype κ] {n : ℕ}
    {A D : Matrix κ κ (Jet ℂ (n+1))}

theorem product_dot (A D : Matrix κ κ (Jet ℂ (n+1))) :
    (A * D).map (Jet.dot n) =
      A.map (Jet.dot n) * D.map (Jet.project n) +
        A.map (Jet.project n) * D.map (Jet.dot n) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,Jet.dot_mul,
    Finset.sum_add_distrib]

theorem inverse_dot (h : A * D = 1) :
    -(D.map (Jet.dot n)) = D.map (Jet.project n) * A.map (Jet.dot n) *
      D.map (Jet.project n) := by
  have hr : D.map (Jet.project n) * A.map (Jet.project n) = 1 := by
    have hi := congrArg (Jet.project n).toRingHom.mapMatrix (mul_eq_one_comm.mp h)
    rw [map_mul,map_one] at hi
    exact hi
  have hz : (1 : Matrix κ κ (Jet ℂ (n+1))).map (Jet.dot n) = 0 := by
    ext i j
    simp only [Matrix.map_apply,Matrix.one_apply,Matrix.zero_apply]
    split
    · exact dot_unit
    exact map_zero _
  have hp := product_dot A D
  rw [h,hz] at hp
  have ha := congrArg (D.map (Jet.project n) * ·) hp
  rw [mul_zero,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,one_mul] at ha
  exact (eq_neg_of_add_eq_zero_left ha.symm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
