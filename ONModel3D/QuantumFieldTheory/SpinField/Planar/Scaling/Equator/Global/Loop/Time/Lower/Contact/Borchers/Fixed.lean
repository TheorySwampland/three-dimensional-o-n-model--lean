module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.FixedEdge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.FixedSlice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Tensor

/-! A fixed vector for the doubled time flow lies on the tensor vacuum line. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Splitting UniqueCFT.Geometry.Wedge
open UniqueCFT.Diamond.Domain (TubeAxis UpperBound)

private theorem axis_coefficient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : TubeAxis E) (v x : E) : UpperBound (fun z => inner ℂ x (D.act z v)) (‖x‖ * ‖v‖) := by
  refine ⟨(innerSL ℂ x).differentiable.comp_differentiableOn (D.upper v).hol,
    (innerSL ℂ x).continuous.comp_continuousOn (D.upper v).cont,fun z hz => ?_⟩
  exact (norm_inner_le_norm x (D.act z v)).trans
    (mul_le_mul_of_nonneg_left (D.contract hz v) (norm_nonneg _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem product_fixed (D : TubeAxis H) (U : Flow (Motion H))
    (ha : ∀ (t : ℝ) (x : H), D.act t x = U t x) {Ω : H}
    (hu : ∀ x : H, (∀ t : ℝ, U t x = x) → x = inner ℂ Ω x • Ω)
    {v : Product H} (hv : ∀ t : ℝ, rep (D.act t) (D.act t) v = v) :
    v = inner ℂ (pair Ω Ω) v • pair Ω Ω := by
  have hreal (t : ℝ) : D.act (t : ℂ) = (↑(U t) : H →L[ℂ] H) :=
    ContinuousLinearMap.ext (ha t)
  have hzero : D.act 0 = 1 := by
    rw [← Complex.ofReal_zero,hreal,U.zero]
    rfl
  have hInv (t : ℝ) : D.act (-(t : ℂ)) * D.act t = 1 := by
    rw [← Complex.ofReal_neg,hreal,hreal]
    apply ContinuousLinearMap.ext
    intro x
    change (U (-t) * U t) x = (1 : Motion H) x
    rw [← U.add,neg_add_cancel,U.zero]
  have hOpp (t : ℝ) : rep (D.act t) 1 v = rep 1 (D.act (-(t : ℂ))) v := by
    have h : rep 1 (D.act (-(t : ℂ))) * rep (D.act t) (D.act t) = rep (D.act t) 1 := by
      rw [rep_mul,one_mul,hInv]
    have he := DFunLike.congr_fun h v
    change rep 1 (D.act (-(t : ℂ))) (rep (D.act t) (D.act t) v) = rep (D.act t) 1 v at he
    rw [hv t] at he
    exact he.symm
  have h (x : Product H) :
      (∀ t : ℝ, inner ℂ x (rep (D.act t) 1 v) = inner ℂ x (rep (D.act 0) 1 v)) ∧
      (∀ t : ℝ, inner ℂ x (rep 1 (D.act t) v) = inner ℂ x (rep 1 (D.act 0) v)) :=
    opposite_constant (axis_coefficient (tensorAxis D (identityAxis H)) v x)
      (axis_coefficient (tensorAxis (identityAxis H) D) v x)
      (fun t => congrArg (inner ℂ x) (hOpp t))
  apply fixed_of_legs U hu
  · intro t
    rw [← hreal t]
    apply ext_inner_left ℂ
    intro x
    simpa only [hzero,rep_one,one_apply_eq_self] using (h x).1 t
  · intro t
    rw [← hreal t]
    apply ext_inner_left ℂ
    intro x
    simpa only [hzero,rep_one,one_apply_eq_self] using (h x).2 t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
