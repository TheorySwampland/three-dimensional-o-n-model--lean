module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Compression

/-! Insert one outer cut on both sides of a product. All norms on
embedded vectors are taken in the original Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y X T : E →L[ℂ] E}

theorem Local.sum {ι : Type*} (s : Finset ι) {A : ι → E →L[ℂ] E}
    (ha : ∀ i ∈ s, Local V M Y (A i)) : Local V M Y (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : pullback V 0 = 0 := by ext x; simp [pullback]
    rw [Finset.sum_empty]
    exact ⟨by rw [he]; exact M.zero_mem,by rw [zero_mul,he,zero_mul]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem Local.of_adjoint {A : ι → E →L[ℂ] E} (ha : ∀ i, Local V M Y (A i))
    (ht : ∀ x, Tendsto (fun i => star (A i) (V x)) l (𝓝 (star X (V x)))) :
    Local V M Y X := by
  have h (x : H) (z : E) : Tendsto (fun i => ⟪V x,A i z⟫_ℂ) l (𝓝 ⟪V x,X z⟫_ℂ) := by
    simpa only [star_eq_adjoint,adjoint_inner_left] using
      (ht x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := z))
  exact Local.limit (l := l) ha (fun x y => h x _) (fun x y => h x _)

theorem Local.of_cut {P : ι → E →L[ℂ] E} (hp : ∀ i, IsSelfAdjoint (P i))
    (ht : ∀ x, Tendsto (fun i => P i (V x)) l (𝓝 (V x)))
    (hy : ∀ i, Commute (P i) Y)
    (ha : ∀ i, Local V M Y (P i * X * P i)) :
    Local V M Y X := by
  have hs (i : ι) : adjoint (P i) = P i := hp i
  have h (x y : H) (T : E →L[ℂ] E) :
      Tendsto (fun i => ⟪V x,(P i * T * P i) (V y)⟫_ℂ) l (𝓝 ⟪V x,T (V y)⟫_ℂ) := by
    have hw (i : ι) : ⟪V x,(P i * T * P i) (V y)⟫_ℂ =
        ⟪P i (V x),T (P i (V y))⟫_ℂ := by
      rw [mul_apply_eq_comp,mul_apply_eq_comp,← adjoint_inner_left,hs]
    simp_rw [hw]
    exact (ht x).inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp (ht y))
  refine Local.limit (l := l) ha (fun x y => h x y X) ?_
  intro x y
  refine (h x y (X * Y)).congr' (Eventually.of_forall fun i => ?_)
  change _ = ⟪V x,(P i * X * P i * Y) (V y)⟫_ℂ
  rw [mul_assoc (P i * X), (hy i).eq]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
