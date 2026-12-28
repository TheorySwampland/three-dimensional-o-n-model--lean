module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-! The Gram formula extends the smeared vacuum vectors along the dense
tensor subspace in the joint Schwartz topology. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} (l : Fin n → Fin 2)
    (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a) (hw : J.Represents W)

include hr had hw

theorem on_span :
    ∃ A : tensorSpan 2 n →L[ℂ] E, ∀ f : tensorSpan 2 n, (f.val, A f) ∈ graph J l := by
  choose a ha using graph_test (J := J) (l := l)
  let T : tensorSpan 2 n →ₗ[ℂ] E := {
    toFun := a
    map_add' := fun f g => unique hr had hw (ha (f + g)) ((graph J l).add_mem (ha f) (ha g))
    map_smul' := fun c f => unique hr had hw (ha (c • f)) ((graph J l).smul_mem c (ha f)) }
  have hc : Continuous (fun f => ‖T f‖) := by
    have he (f : tensorSpan 2 n) : ‖T f‖ = Real.sqrt (blockPair W l l f.val f.val).re := by
      rw [← graph_inner hr had hw (ha f) (ha f)]
      exact norm_eq_sqrt_re_inner (𝕜 := ℂ) (T f)
    simp_rw [he]
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      ((continuous_blockPair W l l).comp (continuous_subtypeVal.prodMk continuous_subtypeVal)))
  have ht : Continuous T := by
    refine continuous_of_continuousAt_zero T ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [map_zero, norm_zero] using hc.tendsto 0
  exact ⟨⟨T, ht⟩, ha⟩

variable [CompleteSpace E]

theorem joint :
    ∃ A : Test 2 n →L[ℂ] E, (∀ f, A (SchwartzMap.productTensor f) = J.wordVector l f) ∧
      ∀ f g, ⟪A f, A g⟫_ℂ = blockPair W l l f g := by
  obtain ⟨T, hT⟩ := on_span l hr had hw
  let e := (tensorSpan 2 n).subtypeL
  let : IsUniformAddGroup (tensorSpan 2 n) :=
    IsUniformInducing.isUniformAddGroup e isUniformEmbedding_subtypeVal.isUniformInducing
  let A := T.extend e
  have hd : DenseRange e := (dense_tensorSpan 2 n).denseRange_subtypeVal
  have ha (f : tensorSpan 2 n) : A (e f) = T f :=
    ContinuousLinearMap.extend_eq T hd isUniformEmbedding_subtypeVal.isUniformInducing f
  refine ⟨A, fun f => ?_, fun f g => ?_⟩
  · let t : tensorSpan 2 n := ⟨SchwartzMap.productTensor f, Submodule.subset_span ⟨f,rfl⟩⟩
    exact (ha t).trans (unique hr had hw (hT t) (product_mem J l f))
  refine (hd.prodMap hd).induction_on (p := fun z =>
    ⟪A z.1, A z.2⟫_ℂ = blockPair W l l z.1 z.2)
    (f,g) (isClosed_eq (by fun_prop) (continuous_blockPair W l l)) ?_
  rintro ⟨u,v⟩
  simp only [Prod.map_apply, ha]
  exact graph_inner hr had hw (hT u) (hT v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end
