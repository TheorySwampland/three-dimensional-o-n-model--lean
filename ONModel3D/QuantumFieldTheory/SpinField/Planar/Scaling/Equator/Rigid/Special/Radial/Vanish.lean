module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Derivation

/-! The defect of a current as a symmetric operator on the local vectors.
It vanishes when a dilation in the double commutant of the invariant
operators rescales it. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open scoped InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {i j : I} {X Y Z V : H →L[ℂ] H}

namespace Current

variable (C : Current Ω I)

/-- The vectors created from the vacuum by the smooth local operators. -/
private def space [Nonempty I] : Submodule ℂ H where
  carrier := {v | ∃ i, ∃ X ∈ C.ops i, X Ω = v}
  zero_mem' := ⟨Classical.arbitrary I,0,zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨i,X,hX,rfl⟩ ⟨j,Y,hY,rfl⟩
    obtain ⟨k,h₁,h₂⟩ := C.directed i j
    exact ⟨k,_,add_mem (h₁ hX) (h₂ hY),rfl⟩
  smul_mem' := by
    rintro c _ ⟨i,X,hX,rfl⟩
    exact ⟨i,_,(C.ops i).smul_mem hX c,rfl⟩

private theorem value_unique (hX : X ∈ C.ops i) (hY : Y ∈ C.ops j) (h : X Ω = Y Ω) :
    C.defect hX C.base = C.defect hY C.base := by
  obtain ⟨k,h₁,h₂⟩ := C.directed i j
  obtain rfl := C.separate (h₁ hX) (h₂ hY) h
  exact C.defect_same hX hY

private def value [Nonempty I] (v : C.space) : H :=
  C.defect v.property.choose_spec.choose_spec.1 C.base

private theorem value_eq [Nonempty I] (v : C.space) (hX : X ∈ C.ops i) (h : X Ω = v.val) :
    C.value v = C.defect hX C.base :=
  C.value_unique _ hX (v.property.choose_spec.choose_spec.2.trans h.symm)

private theorem defect_add (hX : X ∈ C.ops i) (hY : Y ∈ C.ops i) :
    C.defect (add_mem hX hY) C.base = C.defect hX C.base + C.defect hY C.base := by
  have h : C.field i ⟨(X + Y) C.base.val,C.stable (add_mem hX hY) _ C.vacuum⟩ =
      C.field i ⟨X C.base.val,C.stable hX _ C.vacuum⟩ +
        C.field i ⟨Y C.base.val,C.stable hY _ C.vacuum⟩ :=
    map_add (C.field i) ⟨X C.base.val,C.stable hX _ C.vacuum⟩ ⟨Y C.base.val,C.stable hY _ C.vacuum⟩
  simp only [defect]
  rw [h,C.der_add hX hY,add_apply,add_apply]
  abel

private theorem defect_smul (hX : X ∈ C.ops i) (c : ℂ) :
    C.defect ((C.ops i).smul_mem hX c) C.base = c • C.defect hX C.base := by
  have h : C.field i ⟨(c • X) C.base.val,C.stable ((C.ops i).smul_mem hX c) _ C.vacuum⟩ =
      c • C.field i ⟨X C.base.val,C.stable hX _ C.vacuum⟩ :=
    map_smul (C.field i) c ⟨X C.base.val,C.stable hX _ C.vacuum⟩
  simp only [defect]
  rw [h,C.der_smul hX,smul_apply,smul_apply,smul_sub,smul_sub]

private def operator [Nonempty I] : C.space →ₗ[ℂ] H where
  toFun := C.value
  map_add' := by
    intro v w
    obtain ⟨i,X,hX,hv⟩ := v.property
    obtain ⟨j,Y,hY,hw⟩ := w.property
    obtain ⟨k,h₁,h₂⟩ := C.directed i j
    rw [C.value_eq v (h₁ hX) hv,C.value_eq w (h₂ hY) hw,← C.defect_add]
    exact C.value_eq _ (add_mem (h₁ hX) (h₂ hY)) (congrArg₂ (· + ·) hv hw)
  map_smul' := by
    intro c v
    obtain ⟨i,X,hX,hv⟩ := v.property
    rw [C.value_eq v hX hv,RingHom.id_apply,← C.defect_smul]
    exact C.value_eq _ ((C.ops i).smul_mem hX c) (congrArg (c • ·) hv)

private theorem mean_zero (hm : ∀ i, ∀ X ∈ C.ops i,
    ⟪Ω,X (C.field i C.base)⟫_ℂ = ⟪C.field i C.base,X Ω⟫_ℂ) (hX : X ∈ C.ops i) :
    ⟪Ω,C.defect hX C.base⟫_ℂ = 0 := by
  have h := C.symmetric i C.base ⟨X Ω,C.stable hX _ C.vacuum⟩
  change ⟪Ω,C.der X Ω - (C.field i ⟨X Ω,_⟩ - X (C.field i C.base))⟫_ℂ = 0
  change ⟪Ω,C.field i ⟨X Ω,_⟩⟫_ℂ = ⟪C.field i C.base,X Ω⟫_ℂ at h
  rw [inner_sub_right,inner_sub_right,C.der_mean hX,h,hm i X hX,sub_self,sub_zero]

private theorem symmetric_form (hm : ∀ i, ∀ X ∈ C.ops i,
    ⟪Ω,X (C.field i C.base)⟫_ℂ = ⟪C.field i C.base,X Ω⟫_ℂ) (hX : X ∈ C.ops i) (hY : Y ∈ C.ops i) :
    ⟪X Ω,C.defect hY C.base⟫_ℂ = ⟪C.defect hX C.base,Y Ω⟫_ℂ := by
  have h := C.mean_zero hm (mul_mem (star_mem hX) hY)
  rw [C.defect_mul (star_mem hX) hY,inner_add_right] at h
  have ha := C.defect_adjoint (star_mem hX) C.base ⟨Y Ω,C.stable hY _ C.vacuum⟩
  simp only [star_star] at ha
  change ⟪Ω,C.defect (star_mem hX) ⟨Y Ω,_⟩⟫_ℂ = -⟪C.defect hX C.base,Y Ω⟫_ℂ at ha
  change ⟪Ω,C.defect (star_mem hX) ⟨Y Ω,_⟩⟫_ℂ + ⟪Ω,X.adjoint (C.defect hY C.base)⟫_ℂ = 0 at h
  rw [ha,ContinuousLinearMap.adjoint_inner_right] at h
  exact (neg_add_eq_zero.mp h).symm

/-- A current which implements the derivation on the invariant operators
implements it on all smooth local operators. The motion rescales the current
and lies in the double commutant of the invariant operators. -/
theorem implements [Nonempty I] {N : Set (H →L[ℂ] H)} (hs : ∀ Z ∈ N, Z.adjoint ∈ N)
    (hi : ∀ Z ∈ N, ∃ i, Z ∈ C.ops i)
    (h₀ : ∀ i, ∀ Z ∈ N, ∀ h : Z ∈ C.ops i, C.defect h C.base = 0)
    (hm : ∀ i, ∀ X ∈ C.ops i, ⟪Ω,X (C.field i C.base)⟫_ℂ = ⟪C.field i C.base,X Ω⟫_ℂ)
    (hV : ∀ A : H →L[ℂ] H, (∀ Z ∈ N, Z ∘L A = A ∘L Z) → V ∘L A = A ∘L V)
    (hj : Function.Injective V) {c : ℂ} (hc : c ≠ 1)
    (hr : ∀ i X (hX : X ∈ C.ops i), ∃ j Y, ∃ hY : Y ∈ C.ops j,
      Y Ω = V (X Ω) ∧ C.defect hY C.base = c • V (C.defect hX C.base))
    (hX : X ∈ C.ops i) (v : C.domain) : C.defect hX v = 0 := by
  have hz : C.operator = 0 := by
    refine rescaled (S := N) (V := V) C.dense ?_ hs ?_ hV hc hj ?_
    · intro v w
      obtain ⟨i,X,hX,hv⟩ := v.property
      obtain ⟨j,Y,hY,hw⟩ := w.property
      obtain ⟨k,h₁,h₂⟩ := C.directed i j
      change ⟪v.val,C.value w⟫_ℂ = ⟪C.value v,w.val⟫_ℂ
      rw [C.value_eq v (h₁ hX) hv,C.value_eq w (h₂ hY) hw,← hv,← hw]
      exact C.symmetric_form hm _ _
    · intro Z hZ v
      obtain ⟨i,X,hX,hv⟩ := v.property
      obtain ⟨j,hj⟩ := hi Z hZ
      obtain ⟨k,h₁,h₂⟩ := C.directed j i
      have hp := mul_mem (h₁ hj) (h₂ hX)
      refine ⟨⟨k,_,hp,congrArg Z hv⟩,?_⟩
      change C.value _ = Z (C.value v)
      rw [C.value_eq v (h₂ hX) hv]
      refine (C.value_eq _ hp (show (Z * X) Ω = Z v.val from congrArg Z hv)).trans ?_
      rw [C.defect_mul (h₁ hj) (h₂ hX),C.defect_zero (h₁ hj) (h₀ k _ (hs Z hZ) _),zero_add]
    · intro v
      obtain ⟨i,X,hX,hv⟩ := v.property
      obtain ⟨j,Y,hY,he,hd⟩ := hr i X hX
      rw [hv] at he
      refine ⟨⟨j,Y,hY,he⟩,?_⟩
      change C.value _ = c • V (C.value v)
      rw [C.value_eq v hX hv,← hd]
      exact C.value_eq _ hY he
  refine C.defect_zero hX ?_ v
  have hs' := star_mem hX
  rw [← C.value_eq ⟨star X Ω,i,_,hs',rfl⟩ hs' rfl]
  exact DFunLike.congr_fun hz _

end Current

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
