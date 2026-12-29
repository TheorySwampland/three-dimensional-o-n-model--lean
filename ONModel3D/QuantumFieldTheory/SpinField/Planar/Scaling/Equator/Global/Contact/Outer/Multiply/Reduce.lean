module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Compression

/-! Move a magnetic multiplication operator through the physical
compression. On the right it first commutes with the distant insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Reduces (V : H →ₗᵢ[ℂ] E) (M : VonNeumannAlgebra H) (T : E →L[ℂ] E) : Prop where
  mem : pullback V T ∈ M
  act : ∀ x, T (V x) = V (pullback V T x)
  adj : ∀ x, star T (V x) = V (star (pullback V T) x)

variable {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y X T : E →L[ℂ] E}

theorem Reduces.left (ht : Reduces V M T) (X : E →L[ℂ] E) :
    pullback V (T * X) = pullback V T * pullback V X := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner, mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint,
    ht.adj, ← pullback_inner, star_eq_adjoint, adjoint_inner_left, mul_apply_eq_comp]

theorem Reduces.right (ht : Reduces V M T) (X : E →L[ℂ] E) :
    pullback V (X * T) = pullback V X * pullback V T := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,mul_apply_eq_comp,ht.act,mul_apply_eq_comp,pullback_inner]

theorem Local.prepend (hx : Local V M Y X) (ht : pullback V T ∈ M)
    (hs : pullback V (T * X) = pullback V T * pullback V X)
    (hy : pullback V (T * (X * Y)) = pullback V T * pullback V (X * Y)) :
    Local V M Y (T * X) := by
  constructor
  · rw [hs]
    exact M.mul_mem ht hx.mem
  rw [mul_assoc,hy,hx.product,hs,mul_assoc]

theorem Local.mul_left (hx : Local V M Y X) (ht : Reduces V M T) :
    Local V M Y (T * X) :=
  hx.prepend ht.mem (ht.left _) (ht.left _)

theorem Local.mul_right (hx : Local V M Y X) (ht : Reduces V M T) (hy : Commute T Y) :
    Local V M Y (X * T) := by
  have hc : pullback V Y * pullback V T = pullback V T * pullback V Y := by
    rw [← ht.right,← ht.left,hy.eq]
  constructor
  · rw [ht.right]
    exact M.mul_mem hx.mem ht.mem
  rw [mul_assoc,hy.eq,← mul_assoc,ht.right,hx.product,ht.right,mul_assoc,hc,mul_assoc]

theorem Local.sandwich {S : E →L[ℂ] E} (hx : Local V M Y X) (hs : Reduces V M S)
    (ht : Reduces V M T) (hy : Commute T Y) :
    Local V M Y (S * X * T) :=
  (hx.mul_left hs).mul_right ht hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
