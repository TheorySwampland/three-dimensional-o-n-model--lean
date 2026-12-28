module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Local

/-! Density of the analytic family requires only approximation of the
compact windows in one open patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped InnerProductSpace Topology

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {D : Set (Point 2)} {a : Point 2}

theorem Tests.total (ht : Tests P D) (hd : D ∈ 𝓝 a)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i)
    (hw : J.Represents W) (hW : IsWightmanMultiplet W) : Total (vector J (P := P)) := by
  let L := Submodule.span ℂ (Set.range (vector J (P := P)))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine Reeh.vector_zero hr had hw hW hd x ?_
  intro n l f hf
  obtain ⟨A, hA, _⟩ := Reeh.joint l hr had hw
  let T := fun g : Fin n → RealTest => A (SchwartzMap.productTensor (JointField.complexify ∘ g))
  have ht' : Continuous (fun g : Fin n → RealTest => JointField.complexify ∘ g) :=
    continuous_pi fun i => JointField.complexify.continuous.comp (continuous_apply i)
  have hc : Continuous T := A.continuous.comp (SchwartzMap.productTensor_continuous.comp ht')
  have he (g : Fin n → RealTest) : T g = (product J l g).val := hA (JointField.complexify ∘ g)
  let C := {g : RealTest | g ∈ P ∧ Inside D g}
  have hm : f ∈ closure (Set.univ.pi (fun _ : Fin n => C)) :=
    mem_closure_pi.mpr fun i _ => ht _ (hf i)
  rw [← he]
  have hs : IsClosed {g : Fin n → RealTest | ⟪x, T g⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner hc) continuous_const
  refine closure_minimal ?_ hs hm
  intro g hg
  let u : List (Letter P) := List.ofFn fun i => (l i, ⟨g i, (hg i (Set.mem_univ i)).1⟩)
  have hu : T g = vector J u := by
    rw [he]
    simp only [u, vector, state, word, List.map_ofFn, product]
    rfl
  change ⟪x, T g⟫_ℂ = 0
  rw [hu]
  exact (Submodule.mem_orthogonal' _ _).mp hx _ (L.le_topologicalClosure
    (Submodule.subset_span ⟨u,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
end
