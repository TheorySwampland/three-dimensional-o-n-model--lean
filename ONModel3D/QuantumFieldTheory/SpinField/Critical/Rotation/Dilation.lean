module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Double

/-! A symmetric family of graph pairs acts on both summands of the
doubled space. Totality of the first entries implies that this graph is
single valued and densely defined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open WithLp Set Hilbert6.Spectral.Unbounded
open scoped InnerProductSpace

namespace Double

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (x y : ι → H)

def relation : Submodule ℂ (Twin H) :=
  Submodule.span ℂ (range (fun i => toLp 2 (x i,y i)))

theorem first (i : ι) :
    (toLp 2 (x i,0),toLp 2 (0,y i)) ∈ graph (relation x y) := by
  rw [graph_mem]
  refine ⟨(relation x y).le_orthogonal_orthogonal (Submodule.subset_span ⟨i,rfl⟩),?_⟩
  change toLp 2 ((0:H),-(0:H)) ∈ _
  rw [neg_zero]
  exact (relation x y)ᗮ.zero_mem

theorem second (hs : ∀ i j, ⟪y i,x j⟫_ℂ = ⟪x i,y j⟫_ℂ) (i : ι) :
    (toLp 2 (0,x i),toLp 2 (y i,0)) ∈ graph (relation x y) := by
  rw [graph_mem]
  refine ⟨(relation x y)ᗮᗮ.zero_mem,?_⟩
  let q := toLp 2 (y i,-x i)
  have hk : relation x y ≤ LinearMap.ker (innerSL ℂ q).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪q,toLp 2 (x j,y j)⟫_ℂ = 0
    simp [q,prod_inner_apply,hs i j]
  exact ((relation x y).mem_orthogonal' q).mpr fun _ hu => hk hu

def Total (x : ι → H) : Prop := ∀ z : H, (∀ i, ⟪x i,z⟫_ℂ = 0) → z = 0

theorem total_graph (hx : Total x) (hs : ∀ i j, ⟪y i,x j⟫_ℂ = ⟪x i,y j⟫_ℂ)
    (z : Twin H) (hz : ∀ a b, (a,b) ∈ graph (relation x y) → ⟪a,z⟫_ℂ = 0) : z = 0 := by
  apply ofLp_injective 2
  apply Prod.ext
  · exact hx z.fst fun i => by simpa [prod_inner_apply] using hz _ _ (first x y i)
  · exact hx z.snd fun i => by simpa [prod_inner_apply] using hz _ _ (second x y hs i)

variable [CompleteSpace H]

theorem exists_extension (hx : Total x) (hs : ∀ i j, ⟪y i,x j⟫_ℂ = ⟪x i,y j⟫_ℂ) :
    ∃ A : Twin H →ₗ.[ℂ] Twin H, IsSelfAdjoint A ∧
      ∀ i, (toLp 2 (x i,x i),toLp 2 (y i,y i)) ∈ A.graph := by
  let G := graph (relation x y)
  have hsingle (p : Twin H × Twin H) (hp : p ∈ G) (he : p.1 = 0) : p.2 = 0 := by
    have hp' : p ∈ G.adjoint := by rw [show G.adjoint = G from adjoint_graph (relation x y)]; exact hp
    apply total_graph x y hx hs
    intro a b hab
    have hh := (G.mem_adjoint_iff p).mp hp' a b hab
    simpa only [he,inner_zero_right,zero_sub,neg_eq_zero] using hh
  let A := G.toLinearPMap
  have hG : A.graph = G := G.toLinearPMap_graph_eq hsingle
  have hd : Dense (A.domain : Set (Twin H)) := by
    rw [dense_iff_orthogonal_eq_bot,Submodule.eq_bot_iff]
    intro z hz
    apply total_graph x y hx hs
    intro a b hab
    have hmem : (a,b) ∈ A.graph := hG ▸ hab
    exact (A.domain.mem_orthogonal z).mp hz a (LinearPMap.mem_domain_of_mem_graph hmem)
  refine ⟨A,LinearPMap.isSelfAdjoint_def.mpr (LinearPMap.eq_of_eq_graph ?_),fun i => ?_⟩
  · rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,hG]
    exact adjoint_graph (relation x y)
  · rw [hG]
    have hp := G.add_mem (first x y i) (second x y hs i)
    change (toLp 2 (x i + 0,0 + x i),toLp 2 (0 + y i,y i + 0)) ∈ G at hp
    simpa only [add_zero,zero_add] using hp

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
