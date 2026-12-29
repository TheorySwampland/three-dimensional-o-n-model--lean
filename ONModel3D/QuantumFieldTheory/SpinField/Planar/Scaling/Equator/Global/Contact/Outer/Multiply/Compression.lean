module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Invariant

/-! A compression belongs to the local algebra and multiplies correctly
against a fixed distant insertion. Both assertions pass to the limit
by testing just two families of matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Local (V : H →ₗᵢ[ℂ] E) (M : VonNeumannAlgebra H) (Y X : E →L[ℂ] E) : Prop where
  mem : pullback V X ∈ M
  product : pullback V (X * Y) = pullback V X * pullback V Y

variable {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y X T : E →L[ℂ] E}

theorem Local.limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → E →L[ℂ] E}
    (ha : ∀ i, Local V M Y (A i))
    (hx : ∀ x y, Tendsto (fun i => ⟪V x,A i (V y)⟫_ℂ) l (𝓝 ⟪V x,X (V y)⟫_ℂ))
    (hy : ∀ x y, Tendsto (fun i => ⟪V x,A i (Y (V y))⟫_ℂ) l
      (𝓝 ⟪V x,X (Y (V y))⟫_ℂ)) :
    Local V M Y X := by
  have h (x y : H) : Tendsto (fun i => ⟪x,pullback V (A i) y⟫_ℂ) l
      (𝓝 ⟪x,pullback V X y⟫_ℂ) := by simpa only [pullback_inner] using hx x y
  constructor
  · rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro R hR
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← adjoint_inner_left]
    refine tendsto_nhds_unique ((h (adjoint R x) y).congr' ?_) (h x (R y))
    filter_upwards with i
    have he := VonNeumannAlgebra.mem_commutant_iff.mp hR _ (ha i).mem
    rw [adjoint_inner_left, ← mul_apply_eq_comp, ← he, mul_apply_eq_comp]
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [pullback_inner, mul_apply_eq_comp, mul_apply_eq_comp]
    refine tendsto_nhds_unique ((hy x y).congr' ?_) (h x (pullback V Y y))
    filter_upwards with i
    rw [← mul_apply_eq_comp, ← pullback_inner, (ha i).product, mul_apply_eq_comp]

theorem Local.add (hx : Local V M Y X) (ht : Local V M Y T) :
    Local V M Y (X+T) := by
  have h (A B : E →L[ℂ] E) : pullback V (A+B) = pullback V A + pullback V B := by
    ext y
    simp [pullback]
  constructor
  · rw [h]
    exact M.add_mem hx.mem ht.mem
  rw [add_mul,h,h,hx.product,ht.product,add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
