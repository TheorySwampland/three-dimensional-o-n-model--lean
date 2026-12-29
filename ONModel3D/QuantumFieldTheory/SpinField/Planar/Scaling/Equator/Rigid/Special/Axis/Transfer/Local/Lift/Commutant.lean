module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Algebra

/-! Weak commutation on product-letter words passes to all localized
entire pulses and hence to the magnetic algebra that they generate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Probe (Letter)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {B : E →L[ℂ] E}

private theorem pulse_commutes_of_weak {P : Set RealTest} (S : System A P)
    (p : Projection.Entire.Letter P) (t : ℝ)
    (h : ∀ u v : List (Projection.Entire.Letter P),
      ⟪B (Projection.Entire.vector A u),Projection.Entire.vector A (p :: v)⟫_ℂ =
        ⟪B (Projection.Entire.vector A (p :: u)),Projection.Entire.vector A v⟫_ℂ) :
    S.pulse p t * B = B * S.pulse p t := by
  have hpower (u v : List (Projection.Entire.Letter P)) (n : ℕ) :
      ⟪B (Projection.Entire.vector A u),Projection.Entire.iterate A p v n⟫_ℂ =
        ⟪B (Projection.Entire.iterate A p u n),Projection.Entire.vector A v⟫_ℂ := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [Projection.Entire.iterate,List.replicate_succ,List.cons_append,h]
      refine (ih (p :: u)).trans ?_
      simp only [Projection.Entire.iterate,List.replicate_succ',List.append_assoc,List.singleton_append]
  have hseries (u v : List (Projection.Entire.Letter P)) :
      ⟪B (Projection.Entire.vector A u),S.pulse p (-t) (Projection.Entire.vector A v)⟫_ℂ =
        ⟪B (S.pulse p t (Projection.Entire.vector A u)),Projection.Entire.vector A v⟫_ℂ := by
    have h₁ := (S.pulse_sum p v (-t)).mapL (innerSL ℂ (B (Projection.Entire.vector A u)))
    have h₂ := ((S.pulse_sum p u t).mapL B).mapL (innerSLFlip ℂ (Projection.Entire.vector A v))
    refine h₁.unique (h₂.congr_fun fun n => ?_)
    change ⟪B (Projection.Entire.vector A u),
      Projection.Entire.coeff (-t) n • Projection.Entire.iterate A p v n⟫_ℂ =
        ⟪B (Projection.Entire.coeff t n • Projection.Entire.iterate A p u n),
          Projection.Entire.vector A v⟫_ℂ
    rw [map_smul,inner_smul_left,inner_smul_right,System.conj_coeff,hpower]
  apply ContinuousLinearMap.ext_on S.total
  rintro _ ⟨u,rfl⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  suffices he : innerSL ℂ (S.pulse p t (B (Projection.Entire.vector A u))) =
      innerSL ℂ (B (S.pulse p t (Projection.Entire.vector A u))) from
    ext_inner_right ℂ fun y => DFunLike.congr_fun he y
  apply ContinuousLinearMap.ext_on S.total
  rintro _ ⟨v,rfl⟩
  rw [innerSL_apply_apply,innerSL_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_right (S.pulse p t),
    ← ContinuousLinearMap.star_eq_adjoint,S.pulse_star]
  exact hseries u v

theorem mem_commutant_of_letters (S : System A (windows (5/4))) (hw : A.Represents W)
    {D : Set (Point 2)} {Evt : Letter → Prop}
    (he : ∀ (i : Fin 2) (f : RealTest), Projection.Inside D f →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ tsupport ⇑f, Evt (⟨i,n,Reading.event x⟩ : Letter))
    (h : ∀ w v : List Letter, ∀ b, Evt b →
      ⟪B (A.vector (w.map Letter.entry)),A.vector (b.entry :: v.map Letter.entry)⟫_ℂ =
        ⟪B (A.vector (b.entry :: w.map Letter.entry)),A.vector (v.map Letter.entry)⟫_ℂ) :
    B ∈ (S.algebra D).commutant := by
  rw [← SetLike.mem_coe,VonNeumannAlgebra.coe_commutant,S.algebra_eq,
    Set.centralizer_centralizer_centralizer]
  rintro _ ⟨p,hp,t,rfl⟩
  apply pulse_commutes_of_weak S p t
  intro u v
  exact weak_on_words S.regular S.adjoint hw B (p.1,JointField.complexify p.2.val)
    (weak_on_letters S.regular he h p.1 hp)
    (Projection.Entire.word u) (Projection.Entire.word v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
