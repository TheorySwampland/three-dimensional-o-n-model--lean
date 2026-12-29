module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Definition

/-! Extend an operator family with a common initial projection by recording
the residual rows at a fixed output. States in the active space see just the given operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable {U : Type} [Fintype U] [Nonempty B]

theorem complete (S : U → Matrix B A ℝ) (E : Matrix A A ℝ)
    (he : ∑ i, (S i)ᵀ * S i = E) (hs : ∀ i, S i * E = S i) :
    ∃ c : Channel A B, ∀ x y : A → ℝ, E *ᵥ x = x → E *ᵥ y = y →
      c.map (vecMulVec x y) = ∑ i, vecMulVec (S i *ᵥ x) (S i *ᵥ y) := by
  let R := 1 - E
  have ht : Eᵀ = E := by
    rw [← he,transpose_sum]
    simp only [transpose_mul,transpose_transpose]
  have hp : E * E = E := by
    nth_rw 1 [← he]
    simp only [Matrix.sum_mul,Matrix.mul_assoc,hs]
    exact he
  have hr : Rᵀ * R = R := by
    simp only [R,transpose_sub,transpose_one,ht,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,hp,sub_self,sub_zero]
  let b := Classical.arbitrary B
  let L (a : A) := vecMulVec (Pi.single b 1) (R.row a)
  have hl : ∀ a, (L a)ᵀ * L a = vecMulVec (R.row a) (R.row a) := by
    intro a
    rw [show L a = vecMulVec (Pi.single b 1) (R.row a) from rfl,transpose_vecMulVec,vecMulVec_mul_vecMulVec]
    simp
  have ha : (∑ a, (L a)ᵀ * L a) = R := by
    simp_rw [hl]
    refine Eq.trans ?_ hr
    ext i j
    simp only [Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply,transpose_apply,row_apply]
  let F : U ⊕ A → Matrix B A ℝ := Sum.elim S L
  let e := (Fintype.equivFin (U ⊕ A)).symm
  have hsum : ∑ i, (F (e i))ᵀ * F (e i) = 1 := by
    rw [e.sum_comp (fun i => (F i)ᵀ * F i),Fintype.sum_sum_type]
    change (∑ i, (S i)ᵀ * S i) + (∑ i, (L i)ᵀ * L i) = 1
    rw [he,ha,show R = 1-E from rfl,add_sub_cancel]
  refine ⟨⟨Fintype.card (U ⊕ A),F ∘ e,hsum⟩,?_⟩
  intro x y hx _
  have hrx : R *ᵥ x = 0 := by rw [show R = 1-E from rfl,sub_mulVec,one_mulVec,hx,sub_self]
  have hzero (a : A) : L a *ᵥ x = 0 := by
    have heq : R.row a ⬝ᵥ x = 0 := congrFun hrx a
    rw [show L a = vecMulVec (Pi.single b 1) (R.row a) from rfl,vecMulVec_mulVec,heq]
    simp
  let G (i : U ⊕ A) := vecMulVec (F i *ᵥ x) (F i *ᵥ y)
  simp only [map,Function.comp_apply,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  change (∑ i, G (e i)) = _
  rw [e.sum_comp G,Fintype.sum_sum_type]
  have hh (a : A) : G (.inr a) = 0 := by
    change vecMulVec (L a *ᵥ x) (L a *ᵥ y) = 0
    rw [hzero]
    simp
  simp only [hh,Finset.sum_const_zero,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
