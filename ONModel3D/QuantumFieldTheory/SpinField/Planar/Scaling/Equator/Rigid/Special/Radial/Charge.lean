module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Double

/-! A symmetric operator on a dense space commutes with a self-adjoint family.
Its closed graph is then invariant under the double commutant. If a motion in
the double commutant rescales the operator, the operator is zero. This is how
a scaling charge is seen to be the same on every symmetry sector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {K : Submodule 𝕜 H} {f : K →ₗ[𝕜] H} {V : H →L[𝕜] H} {S : Set (H →L[𝕜] H)}

/-- The closed graph of an operator on a subspace. -/
@[expose] def closedGraph (f : K →ₗ[𝕜] H) : Submodule 𝕜 (WithLp 2 (H × H)) :=
  (LinearMap.range ((WithLp.linearEquiv 2 𝕜 (H × H)).symm.toLinearMap ∘ₗ
    K.subtype.prod f)).topologicalClosure

theorem pair_mem (x : K) : WithLp.toLp 2 (x.val,f x) ∈ closedGraph f :=
  subset_closure ⟨x,rfl⟩

/-- A symmetric operator on a dense space has a graph as its closure. -/
theorem vertical (hd : Dense (K : Set H)) (hf : ∀ x y : K, ⟪x.val,f y⟫_𝕜 = ⟪f x,y.val⟫_𝕜)
    {y : H} (hy : WithLp.toLp 2 ((0:H),y) ∈ closedGraph f) : y = 0 := by
  have h (x : K) {z : WithLp 2 (H × H)} (hz : z ∈ closedGraph f) :
      ⟪x.val,z.snd⟫_𝕜 = ⟪f x,z.fst⟫_𝕜 := by
    refine closure_minimal (s := (LinearMap.range ((WithLp.linearEquiv 2 𝕜 (H × H)).symm.toLinearMap ∘ₗ
      K.subtype.prod f) : Set (WithLp 2 (H × H)))) (t := {z | ⟪x.val,z.snd⟫_𝕜 = ⟪f x,z.fst⟫_𝕜}) ?_
      (isClosed_eq (continuous_const.inner (WithLp.sndL 2 𝕜 H H).continuous)
        (continuous_const.inner (WithLp.fstL 2 𝕜 H H).continuous)) hz
    rintro _ ⟨w,rfl⟩
    exact hf x w
  refine hd.eq_zero_of_inner_right 𝕜 fun x hx => ?_
  exact (h ⟨x,hx⟩ hy).trans (inner_zero_right _)

/-- A symmetric operator which commutes with the family and is rescaled by a
motion in its double commutant vanishes. -/
theorem rescaled [CompleteSpace H] (hd : Dense (K : Set H))
    (hf : ∀ x y : K, ⟪x.val,f y⟫_𝕜 = ⟪f x,y.val⟫_𝕜) (hs : ∀ X ∈ S, X.adjoint ∈ S)
    (hS : ∀ X ∈ S, ∀ x : K, ∃ h : X x.val ∈ K, f ⟨_,h⟩ = X (f x))
    (hV : ∀ C : H →L[𝕜] H, (∀ X ∈ S, X ∘L C = C ∘L X) → V ∘L C = C ∘L V)
    {c : 𝕜} (hc : c ≠ 1) (hi : Function.Injective V)
    (hm : ∀ x : K, ∃ h : V x.val ∈ K, f ⟨_,h⟩ = c • V (f x)) : f = 0 := by
  ext x
  obtain ⟨h,he⟩ := hm x
  have h₁ : double V (WithLp.toLp 2 (x.val,f x)) ∈ closedGraph f := by
    refine double_mem hs (Submodule.isClosed_topologicalClosure _) (fun X hX z hz => ?_) hV
      (pair_mem x)
    refine map_mem_closure (double X).continuous hz ?_
    rintro _ ⟨w,rfl⟩
    obtain ⟨h,he⟩ := hS X hX w
    exact ⟨⟨_,h⟩,congrArg (fun y => WithLp.toLp 2 (X w.val,y)) he⟩
  have h₂ := (closedGraph f).sub_mem (pair_mem (f := f) ⟨_,h⟩) h₁
  have h₃ : WithLp.toLp 2 (V x.val,f ⟨_,h⟩) - double V (WithLp.toLp 2 (x.val,f x)) =
      WithLp.toLp 2 ((0:H),(c-1) • V (f x)) := by
    apply WithLp.ofLp_injective
    ext
    · exact sub_self _
    · change f ⟨_,h⟩ - V (f x) = _
      rw [he,sub_smul,one_smul]
  rw [h₃] at h₂
  have hz := (smul_eq_zero.mp (vertical hd hf h₂)).resolve_left (sub_ne_zero.mpr hc)
  exact hi (hz.trans (map_zero V).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
