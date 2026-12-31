module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Move

/-! The real vector space of self-adjoint preparation tests carries
two linear maps, the scalar response and the modular quarter vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Modular Quarter
open Refined.Blend (Affine)
open Cap.Local (response)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {F : H → ℝ}

def self (M : VonNeumannAlgebra H) : Submodule ℝ (H →L[ℂ] H) where
  carrier := {Z | Z ∈ M ∧ star Z = Z}
  zero_mem' := ⟨zero_mem _,star_zero _⟩
  add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1,by rw [star_add,hx.2,hy.2]⟩
  smul_mem' := by
    intro a Y hy
    rw [← Complex.coe_smul]
    exact ⟨M.toStarSubalgebra.smul_mem hy.1 _,by rw [star_smul,hy.2,Complex.star_def,Complex.conj_ofReal]⟩

def line (h : Affine M Ω F) : self M.commutant →ₗ[ℝ] ℝ where
  toFun Z := response F Ω (Z.val Ω)
  map_add' X Y := add h ⟨_,X.property.1,rfl⟩ ⟨_,Y.property.1,rfl⟩
  map_smul' a Y := scale h ⟨_,Y.property.1,rfl⟩ a

omit [CompleteSpace H] in
theorem reach_scale {V : ℝ → H →ₗᵢ[ℂ] H} {b : ℝ}
    (h : Reach (fun t => V t) x y b) (a : ℂ) :
    Reach (fun t => V t) (a • x) (a • y) b := by
  obtain ⟨f,hd,hc,⟨C,hC⟩,he,hf⟩ := h
  let L := a • ContinuousLinearMap.id ℂ H
  refine ⟨L ∘ f,L.differentiable.comp_differentiableOn hd,L.continuous.comp_continuousOn hc,
    ⟨‖L‖*C,fun w hw ht => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC w hw ht) (norm_nonneg _))⟩,?_,?_⟩
  · intro t
    change a • f t = V t (a • x)
    rw [he,map_smul]
  intro t
  change a • f _ = V t (a • y)
  rw [hf,map_smul]

variable (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)

theorem quarter_reach (X : self M) :
    Reach (fun t => unitary (standard h h') t) (X.val Ω) (test h h' X.val (π/2)) (π/2) := by
  have he := Gap.reaches h h' X.property.1
  rwa [X.property.2] at he

def quarter : self M →ₗ[ℝ] H where
  toFun X := test h h' X.val (π/2)
  map_add' X Y := by
    let V := fun t => (unitary (standard h h') t).toLinearIsometry
    have e := quarter_reach h h' X
    have f := reach_scale (V := V) (quarter_reach h h' Y) (-1:ℂ)
    rw [neg_smul,one_smul,neg_smul,one_smul] at f
    have g := Reach.sub (U := V) e f
    rw [sub_neg_eq_add,sub_neg_eq_add] at g
    exact Scalar.unique (V := V) (fun _ => motion_zero ..) (half_pos Real.pi_pos)
      (quarter_reach h h' (X+Y)) g
  map_smul' a X := by
    let V := fun t => (unitary (standard h h') t).toLinearIsometry
    have g := reach_scale (V := V) (quarter_reach h h' X) (a:ℂ)
    rw [Complex.coe_smul,Complex.coe_smul] at g
    exact Scalar.unique (V := V) (fun _ => motion_zero ..) (half_pos Real.pi_pos)
      (quarter_reach h h' (a • X)) g

theorem quarter_le (hΩ : ‖Ω‖ = 1) (X : self M) : ‖quarter h h' X‖ ≤ ‖X‖ := by
  have he := test_norm h h' X.property.1
  rw [X.property.2,← sq] at he
  exact (le_of_sq_le_sq he (norm_nonneg _)).trans ((X.val.le_opNorm Ω).trans_eq (by rw [hΩ,mul_one]; rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
