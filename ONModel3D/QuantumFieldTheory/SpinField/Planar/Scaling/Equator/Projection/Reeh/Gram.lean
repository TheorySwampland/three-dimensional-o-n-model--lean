module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Density
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior

/-!
# Joint smeared vectors in a given realization

The measured Gram form fixes a continuous vector-valued map on
each space of joint tests. Work first on the graph spanned by the
product tensors to avoid choosing a tensor decomposition.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} {l : Fin n → Fin 2}
    (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a) (hw : J.Represents W)

include hw in
theorem moment_vector (u : Word 2 (Fin 2)) :
    moment W u = ⟪J.vacuum.val, J.vector u⟫_ℂ := by
  rw [moment, hw _ _ _ _ (SchwartzMap.productTensor_apply _)]
  change ⟪J.vacuum.val, J.vector (make (labels u) (tests u))⟫_ℂ = _
  rw [make_labels_tests]

include hr had hw in
theorem pairing_vector (u v : Word 2 (Fin 2)) :
    pairing W u v = ⟪J.vector u, J.vector v⟫_ℂ := by
  have he : J.starWord u = reverseAdjoint u := by
    simp only [JointField.starWord, reverseAdjoint, had]
    rfl
  rw [pairing, moment_vector hw, JointField.vector, JointField.vector,
    JointField.vector, adjoint_word hr, he]
  simp only [JointField.word, List.map_append, List.prod_append]
  rfl

def graph (J : JointField 2 E (Fin 2)) (l : Fin n → Fin 2) :
    Submodule ℂ (Test 2 n × E) :=
  Submodule.span ℂ (Set.range fun f : Fin n → Window 2 =>
    (SchwartzMap.productTensor f, J.wordVector l f))

theorem product_mem (J : JointField 2 E (Fin 2)) (l : Fin n → Fin 2) (f : Fin n → Window 2) :
    (SchwartzMap.productTensor f, J.wordVector l f) ∈ graph J l :=
  Submodule.subset_span ⟨f, rfl⟩

theorem graph_test (f : tensorSpan 2 n) : ∃ x : E, (f.val, x) ∈ graph J l := by
  obtain ⟨f, hf⟩ := f
  change ∃ x : E, (f, x) ∈ graph J l
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact ⟨_, product_mem J l u⟩
  | zero => exact ⟨0, (graph J l).zero_mem⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y, (graph J l).add_mem hx hy⟩
  | smul c _ _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨c • x, (graph J l).smul_mem c hx⟩

include hr had hw

private theorem product_inner (f : Fin n → Window 2) {b : Test 2 n × E}
    (hb : b ∈ graph J l) :
    ⟪J.wordVector l f, b.2⟫_ℂ = blockPair W l l (SchwartzMap.productTensor f) b.1 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨g,rfl⟩ := hb
    exact ((blockPair_products W l l f g).trans (pairing_vector hr had hw _ _)).symm
  | zero => simp [blockPair, SchwartzMap.conjTensorProduct_zero_right]
  | add _ _ _ _ ha hb =>
    rw [Prod.snd_add, inner_add_right, ha, hb]
    simp only [blockPair, Prod.fst_add, SchwartzMap.conjTensorProduct_add_right, map_add]
  | smul c _ _ ha =>
    rw [Prod.smul_snd, inner_smul_right, ha]
    simp only [blockPair, Prod.smul_fst, SchwartzMap.conjTensorProduct_smul_right,
      map_smul, smul_eq_mul]

theorem graph_inner {a b : Test 2 n × E} (ha : a ∈ graph J l) (hb : b ∈ graph J l) :
    ⟪a.2, b.2⟫_ℂ = blockPair W l l a.1 b.1 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,rfl⟩ := ha
    exact product_inner hr had hw f hb
  | zero => simp [blockPair, SchwartzMap.conjTensorProduct_zero_left]
  | add _ _ _ _ hc hd =>
    rw [Prod.snd_add, inner_add_left, hc, hd]
    simp only [blockPair, Prod.fst_add, SchwartzMap.conjTensorProduct_add_left, map_add]
  | smul c _ _ hc =>
    rw [Prod.smul_snd, inner_smul_left, hc]
    simp only [blockPair, Prod.smul_fst, SchwartzMap.conjTensorProduct_smul_left,
      map_smul, smul_eq_mul]

theorem unique {f : Test 2 n} {x y : E} (hx : (f,x) ∈ graph J l)
    (hy : (f,y) ∈ graph J l) : x = y := by
  have h := (graph J l).sub_mem hx hy
  have he := graph_inner hr had hw h h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_self, blockPair,
    SchwartzMap.conjTensorProduct_zero_left, map_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end
