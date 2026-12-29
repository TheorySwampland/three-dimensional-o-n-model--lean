module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint
public import UniqueCFT.Field.Spectrum.Gram

/-! A transformation preserving the vacuum moments and conjugation
acts isometrically in the given joint realization. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open UniqueCFT.GNS.Spectrum.Wick (SameGram)

@[expose] def mapTests (φ : Window 2 → Window 2) (w : Word 2 (Fin 2)) : Word 2 (Fin 2) :=
  w.map fun a => (a.1, φ a.2)

theorem mapTests_make (φ : Window 2 → Window 2) (w : Word 2 (Fin 2)) :
    mapTests φ w = make (labels w) (φ ∘ tests w) := by
  conv_lhs => rw [← make_labels_tests w]
  simp only [mapTests, make, List.map_ofFn]
  rfl

theorem moment_mapTests (W : JointDistribution 2 (Fin 2)) (φ : Window 2 → Window 2)
    (w : Word 2 (Fin 2)) (g : Test 2 w.length)
    (hg : ∀ x, g x = ∏ i, φ (tests w i) (x i)) :
    moment W (mapTests φ w) = W w.length (labels w) g := by
  rw [mapTests_make, moment_make]
  congr 1
  exact SchwartzMap.ext fun x => (SchwartzMap.productTensor_apply _ _).trans (hg x).symm

private theorem mapTests_reverseAdjoint {φ : Window 2 → Window 2}
    (hc : ∀ f, φ (JointField.conjugate f) = JointField.conjugate (φ f)) (w : Word 2 (Fin 2)) :
    mapTests φ (reverseAdjoint w) = reverseAdjoint (mapTests φ w) := by
  simp only [mapTests, reverseAdjoint, ← List.map_reverse, List.map_map]
  congr 1
  funext a
  exact Prod.ext rfl (hc a.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)

include hr had hw in
private theorem wordGram {φ : Window 2 → Window 2}
    (hc : ∀ f, φ (JointField.conjugate f) = JointField.conjugate (φ f))
    (hm : ∀ w, moment W (mapTests φ w) = moment W w) :
    SameGram J.vector (fun w => J.vector (mapTests φ w)) := by
  intro u v
  rw [← Projection.Reeh.pairing_vector hr had hw, ← Projection.Reeh.pairing_vector hr had hw,
    pairing, pairing, ← mapTests_reverseAdjoint hc]
  simpa only [mapTests, List.map_append] using hm (reverseAdjoint u ++ v)

variable [CompleteSpace E]

def wordAction {φ : Window 2 → Window 2}
    (hc : ∀ f, φ (JointField.conjugate f) = JointField.conjugate (φ f))
    (hm : ∀ w, moment W (mapTests φ w) = moment W w) : E →ₗᵢ[ℂ] E :=
  (wordGram hr had hw hc hm).isometry hr.cyclic

theorem wordAction_apply {φ : Window 2 → Window 2}
    (hc : ∀ f, φ (JointField.conjugate f) = JointField.conjugate (φ f))
    (hm : ∀ w, moment W (mapTests φ w) = moment W w) (w : Word 2 (Fin 2)) :
    wordAction hr had hw hc hm (J.vector w) = J.vector (mapTests φ w) :=
  (wordGram hr had hw hc hm).isometry_apply hr.cyclic w

theorem continuous_wordAction {Y : Type*} [TopologicalSpace Y] {φ : Y → Window 2 → Window 2}
    (hc : ∀ a f, φ a (JointField.conjugate f) = JointField.conjugate (φ a f))
    (hm : ∀ a w, moment W (mapTests (φ a) w) = moment W w)
    (hφ : ∀ f, Continuous fun a => φ a f) (x : E) :
    Continuous fun a => wordAction hr had hw (hc a) (hm a) x := by
  let U (a : Y) := wordAction hr had hw (hc a) (hm a)
  have hword (w : Word 2 (Fin 2)) : Continuous fun a => U a (J.vector w) := by
    obtain ⟨A, hA, _⟩ := Projection.Reeh.joint (labels w) hr had hw
    have he (a : Y) : U a (J.vector w) = A (SchwartzMap.productTensor (φ a ∘ tests w)) := by
      dsimp only [U]
      rw [wordAction_apply, mapTests_make, hA]
      rfl
    simp only [he]
    exact A.continuous.comp
      (SchwartzMap.productTensor_continuous.comp (continuous_pi fun i => hφ (tests w i)))
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range J.vector), Continuous fun a => U a y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact hword w
    | zero =>
      simp only [map_zero]
      exact continuous_const
    | add y z _ _ hy hz =>
      simp only [map_add]
      exact hy.add hz
    | smul c y _ hy =>
      simp only [map_smul]
      exact hy.const_smul c
  obtain ⟨g, hg, hx⟩ := mem_closure_iff_seq_limit.mp (hr.cyclic x)
  have ht : TendstoUniformly (fun n a => U a (g n)) (fun a => U a x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn a
    rw [LinearIsometry.dist_map, dist_comm]
    exact hn
  exact ht.continuous (Eventually.of_forall fun n => hspan (g n) (hg n)).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
