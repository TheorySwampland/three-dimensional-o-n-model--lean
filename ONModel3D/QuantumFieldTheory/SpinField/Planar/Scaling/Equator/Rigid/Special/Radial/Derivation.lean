module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Charge
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Algebra.Star.Subalgebra

/-! A local current against a derivation of smooth local operators. On the
invariant operators the current implements the derivation. The defect is then
a symmetric operator on the local vectors which commutes with the invariant
operators. A dilation in their double commutant rescales it, so it is zero:
the current implements the derivation on every charged operator as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open scoped InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Smooth local operators, an unbounded current on a common domain which is
cut off in the region with index i, and a derivation of the operators. -/
structure Current (Ω : H) (I : Type*) where
  ops : I → StarSubalgebra ℂ (H →L[ℂ] H)
  directed : Directed (· ≤ ·) ops
  domain : Submodule ℂ H
  vacuum : Ω ∈ domain
  stable : ∀ {i X}, X ∈ ops i → ∀ v ∈ domain, X v ∈ domain
  field : I → domain →ₗ[ℂ] H
  symmetric : ∀ i (v w : domain), ⟪v.val,field i w⟫_ℂ = ⟪field i v,w.val⟫_ℂ
  der : (H →L[ℂ] H) → H →L[ℂ] H
  der_mem : ∀ {i X}, X ∈ ops i → der X ∈ ops i
  der_add : ∀ {i X Y}, X ∈ ops i → Y ∈ ops i → der (X + Y) = der X + der Y
  der_smul : ∀ {i X}, X ∈ ops i → ∀ c : ℂ, der (c • X) = c • der X
  der_mul : ∀ {i X Y}, X ∈ ops i → Y ∈ ops i → der (X * Y) = der X * Y + X * der Y
  der_star : ∀ {i X}, X ∈ ops i → der (star X) = -star (der X)
  der_mean : ∀ {i X}, X ∈ ops i → ⟪Ω,der X Ω⟫_ℂ = 0
  same : ∀ {i j X} (hi : X ∈ ops i) (_ : X ∈ ops j),
    field i ⟨X Ω,stable hi _ vacuum⟩ - X (field i ⟨Ω,vacuum⟩) =
      field j ⟨X Ω,stable hi _ vacuum⟩ - X (field j ⟨Ω,vacuum⟩)
  outside : I → Set (H →L[ℂ] H)
  outside_dense : ∀ i, Dense ((fun Y : H →L[ℂ] H => Y Ω) '' outside i)
  outside_stable : ∀ {i Y}, Y ∈ outside i → ∀ v ∈ domain, Y v ∈ domain
  outside_commute : ∀ {i X Y}, X ∈ ops i → Y ∈ outside i → X * Y = Y * X
  outside_field : ∀ {i Y} (h : Y ∈ outside i) (v : domain),
    field i ⟨Y v,outside_stable h _ v.property⟩ = Y (field i v)
  dense : Dense {v | ∃ i, ∃ X ∈ ops i, X Ω = v}

namespace Current

variable {Ω : H} (C : Current Ω I) {i j : I} {X Y Z : H →L[ℂ] H}

/-- The commutator with the current minus the derivation, on a domain vector. -/
def defect (hX : X ∈ C.ops i) (v : C.domain) : H :=
  C.der X v - (C.field i ⟨X v,C.stable hX _ v.property⟩ - X (C.field i v))

/-- The vacuum as a vector of the domain. -/
def base : C.domain := ⟨Ω,C.vacuum⟩

theorem separate (hX : X ∈ C.ops i) (hY : Y ∈ C.ops i) (h : X Ω = Y Ω) : X = Y := by
  refine DFunLike.coe_injective (X.continuous.ext_on (C.outside_dense i) Y.continuous ?_)
  rintro _ ⟨Z,hZ,rfl⟩
  have h₁ := DFunLike.congr_fun (C.outside_commute hX hZ) Ω
  have h₂ := DFunLike.congr_fun (C.outside_commute hY hZ) Ω
  change X (Z Ω) = Z (X Ω) at h₁
  change Y (Z Ω) = Z (Y Ω) at h₂
  change X (Z Ω) = Y (Z Ω)
  rw [h₁,h₂,h]

theorem defect_same (hi : X ∈ C.ops i) (hj : X ∈ C.ops j) :
    C.defect hi C.base = C.defect hj C.base :=
  congrArg (C.der X Ω - ·) (C.same hi hj)

/-- The defect of an operator is a symmetric form up to the sign of the adjoint. -/
theorem defect_adjoint (hX : X ∈ C.ops i) (v w : C.domain) :
    ⟪v.val,C.defect hX w⟫_ℂ = -⟪C.defect (star_mem hX) v,w.val⟫_ℂ := by
  have h₁ := C.symmetric i v ⟨X w,C.stable hX _ w.property⟩
  have h₂ := C.symmetric i ⟨star X v,C.stable (star_mem hX) _ v.property⟩ w
  have ha (T : H →L[ℂ] H) (a b : H) : ⟪star T a,b⟫_ℂ = ⟪a,T b⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left T b a
  simp only [defect,inner_sub_right,inner_sub_left,C.der_star hX,neg_apply,inner_neg_left,ha,h₁,← h₂]
  ring

/-- A defect which vanishes on the vacuum vanishes on the whole domain. -/
theorem defect_zero (hX : X ∈ C.ops i) (hs : C.defect (star_mem hX) C.base = 0)
    (v : C.domain) : C.defect hX v = 0 := by
  refine (C.outside_dense i).eq_zero_of_inner_right ℂ ?_
  rintro _ ⟨Y,hY,rfl⟩
  have h := C.defect_adjoint hX ⟨Y Ω,C.outside_stable hY _ C.vacuum⟩ v
  have he : C.defect (star_mem hX) ⟨Y Ω,C.outside_stable hY _ C.vacuum⟩ =
      Y (C.defect (star_mem hX) C.base) := by
    have hc {T : H →L[ℂ] H} (hT : T ∈ C.ops i) (w : H) : T (Y w) = Y (T w) :=
      DFunLike.congr_fun (C.outside_commute hT hY) w
    have h₁ := C.outside_field hY ⟨star X Ω,C.stable (star_mem hX) _ C.vacuum⟩
    have h₂ := C.outside_field hY C.base
    have h₃ : C.field i ⟨star X (Y Ω),C.stable (star_mem hX) _ (C.outside_stable hY _ C.vacuum)⟩ =
        Y (C.field i ⟨star X Ω,C.stable (star_mem hX) _ C.vacuum⟩) :=
      (congrArg (C.field i) (Subtype.ext (hc (star_mem hX) Ω))).trans h₁
    change C.der (star X) (Y Ω) - (C.field i ⟨star X (Y Ω),_⟩ - star X (C.field i ⟨Y Ω,_⟩)) =
      Y (C.der (star X) Ω - (C.field i ⟨star X Ω,_⟩ - star X (C.field i C.base)))
    rw [h₃,map_sub,map_sub,← hc (star_mem hX),← hc (C.der_mem (star_mem hX))]
    exact congrArg (fun w => _ - (_ - star X w)) h₂
  rw [he,hs,map_zero,inner_zero_left,neg_zero] at h
  exact h

theorem defect_mul (hX : X ∈ C.ops i) (hY : Y ∈ C.ops i) (v : C.domain) :
    C.defect (mul_mem hX hY) v =
      C.defect hX ⟨Y v,C.stable hY _ v.property⟩ + X (C.defect hY v) := by
  simp only [defect,C.der_mul hX hY,add_apply,mul_apply_eq_comp,map_sub]
  abel

end Current

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
