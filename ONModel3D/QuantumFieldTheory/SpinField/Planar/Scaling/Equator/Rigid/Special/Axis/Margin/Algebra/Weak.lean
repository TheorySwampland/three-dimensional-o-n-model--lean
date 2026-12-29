module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak.Graph

/-! Weak commutation on the common field domain gives locality of the entire pulse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical QFTInfra.WightmanAxiom
open Equator.Projection (Weak)
open Equator.Projection.Entire (System Letter vector state state_cons iterate coeff)
open scoped InnerProductSpace

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E}

theorem pulse_mem_of_weak (S : System J P) (p : Letter P) (h : Weak J M p.1 p.2.val) (t : ℝ) :
    S.pulse p t ∈ M := by
  rw [← M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro B hB
  have hstep (u v : List (Letter P)) :
      ⟪B (vector J u),vector J (p :: v)⟫_ℂ = ⟪B (vector J (p :: u)),vector J v⟫_ℂ := by
    simpa only [vector,state_cons] using h B hB (state J u) (state J v)
  have hpower (u v : List (Letter P)) (n : ℕ) :
      ⟪B (vector J u),iterate J p v n⟫_ℂ = ⟪B (iterate J p u n),vector J v⟫_ℂ := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [iterate,List.replicate_succ,List.cons_append,hstep]
      refine (ih (p :: u)).trans ?_
      simp only [iterate,List.replicate_succ',List.append_assoc,List.singleton_append]
  have hseries (s : ℝ) (u v : List (Letter P)) :
      ⟪B (vector J u),S.pulse p s (vector J v)⟫_ℂ =
        ⟪B (S.pulse p (-s) (vector J u)),vector J v⟫_ℂ := by
    have hl := (S.pulse_sum p v s).mapL (innerSL ℂ (B (vector J u)))
    have hr := ((S.pulse_sum p u (-s)).mapL B).mapL (innerSLFlip ℂ (vector J v))
    refine hl.unique (hr.congr_fun fun n => ?_)
    change ⟪B (vector J u),coeff s n • iterate J p v n⟫_ℂ =
      ⟪B (coeff (-s) n • iterate J p u n),vector J v⟫_ℂ
    rw [map_smul,inner_smul_left,inner_smul_right,System.conj_coeff,neg_neg,hpower]
  apply ContinuousLinearMap.ext_on S.total
  rintro _ ⟨u,rfl⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  suffices he : innerSL ℂ (S.pulse p t (B (vector J u))) =
      innerSL ℂ (B (S.pulse p t (vector J u))) from
    ext_inner_right ℂ fun y => (DFunLike.congr_fun he y).symm
  apply ContinuousLinearMap.ext_on S.total
  rintro _ ⟨v,rfl⟩
  rw [innerSL_apply_apply,innerSL_apply_apply]
  have hstar : (S.pulse p (-t)).adjoint = S.pulse p t := by
    rw [← ContinuousLinearMap.star_eq_adjoint,S.pulse_star,neg_neg]
  calc
    ⟪S.pulse p t (B (vector J u)),vector J v⟫_ℂ =
        ⟪B (vector J u),S.pulse p (-t) (vector J v)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left,hstar]
    _ = ⟪B (S.pulse p t (vector J u)),vector J v⟫_ℂ := by
      simpa only [neg_neg] using hseries (-t) u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
