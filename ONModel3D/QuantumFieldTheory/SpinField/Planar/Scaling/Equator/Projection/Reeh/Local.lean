module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg

/-!
# Local cyclicity for arbitrary real component words

Spectral uniqueness first acts on one ordered vacuum-to-vector
distribution. It applies both to the total space and to a single
magnetic component in its own closed complex span.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule
open Critical.Rotation (productTest productTest_apply)
open scoped InnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} {D D₀ : Set (Point 2)} {a : Point 2}
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) (hd : D₀ ∈ 𝓝 a)

include hr had hw hW hd

theorem word_zero (l : Fin n → Fin 2) (x : E)
    (h : ∀ f : Fin n → RealTest, (∀ i, Inside D₀ (f i)) → ⟪x, (product J l f).val⟫_ℂ = 0)
    (g : Fin n → Window 2) : ⟪x, J.wordVector l g⟫_ℂ = 0 := by
  obtain ⟨A, ha, hb⟩ := joint l hr had hw
  obtain ⟨V, hv, hz⟩ := patch ((innerSL ℂ x).comp A) hd (by
    intro f hf
    have he : productTest f = SchwartzMap.productTensor (JointField.complexify ∘ f) := by
      refine SchwartzMap.ext fun z => ?_
      rw [productTest_apply, Complex.ofReal_prod, SchwartzMap.productTensor_apply]
      rfl
    change ⟪x, A (productTest f)⟫_ℂ = 0
    rw [he, ha]
    exact h f hf)
  rw [← ha]
  exact spectral_zero hW hb x hv hz _

theorem vector_zero (x : E)
    (h : ∀ (m : ℕ) (l : Fin m → Fin 2) (f : Fin m → RealTest),
      (∀ i, Inside D₀ (f i)) → ⟪x, (product J l f).val⟫_ℂ = 0) :
    x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id)
    continuous_const) (hr.cyclic x)
  intro z hz
  change ⟪x, z⟫_ℂ = 0
  change z ∈ Submodule.span ℂ (Set.range J.vector) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, rfl⟩ := hz
    have hv := word_zero hr had hw hW hd (labels u) x (h _ _) (tests u)
    change ⟪x, J.vector (make (labels u) (tests u))⟫_ℂ = 0 at hv
    rwa [make_labels_tests] at hv
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, zero_add]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

theorem subcyclic (hsub : D₀ ⊆ D) (S : Sector J D H) :
    Dense (Submodule.span ℂ (windows S.vector D₀) : Set H) := by
  let L := Submodule.span ℂ (windows S.vector D₀)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  have hzero (f : Fin 1 → RealTest) (hf : ∀ i, Inside D₀ (f i)) :
      ⟪S.embed x, (product J (fun _ => 0) f).val⟫_ℂ = 0 := by
    have hmem : S.vector (f 0) ∈ L.topologicalClosure :=
      L.le_topologicalClosure (Submodule.subset_span ⟨f 0, hf 0, rfl⟩)
    have he := (mem_orthogonal' _ _).mp hx _ hmem
    rw [← S.embed.inner_map_map x, S.apply _ ⟨(hf 0).1, (hf 0).2.trans hsub⟩] at he
    simpa only [product, JointField.word, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, leg, field] using he

  have hz (f : RealTest) (hf : Inside D f) : ⟪x, S.vector f⟫_ℂ = 0 := by
    rw [← S.embed.inner_map_map, S.apply f hf]
    have h := word_zero hr had hw hW hd (fun _ : Fin 1 => 0) (S.embed x) hzero
      (fun _ => JointField.complexify f)
    simpa only [JointField.wordVector, JointField.vector, JointField.word,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, leg, field] using h
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id)
    continuous_const) (S.cyclic x)
  intro z h
  change ⟪x, z⟫_ℂ = 0
  change z ∈ Submodule.span ℂ (windows S.vector D) at h
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact hz f hf
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, zero_add]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end
