module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-! # Removing a point from the support region

The cutoff for a word can be applied to every slot at once. Its
supports shrink, so a previously excluded point stays excluded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace regionSpace_mono raw_mem)

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem excise (s : System Q Δ) (U : Set (Point 2)) (x : Point 2) :
    regionSpace s.regular.products U = regionSpace s.regular.products (U \ {x}) := by
  refine le_antisymm ?_ (regionSpace_mono _ Set.sdiff_subset)
  refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
  refine Submodule.span_le.mpr ?_
  rintro P ⟨a,ha,rfl⟩
  let g (j : ℕ) (i : Fin a.n) := Law.excise x j (a.f i) (ha i).1
  have ht := Law.color_tendsto s.regular.products s.moments a.l
    (g := g) (f := a.f) (x := x) (fun i => Law.approximates_excise (ha i).1)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun j => Submodule.subset_span ?_)
  refine ⟨⟨a.n,a.l,g j⟩,fun i => ⟨Law.excise_compact x j _ (ha i).1,?_⟩,rfl⟩
  intro y hy
  refine ⟨(ha i).2 (Law.excise_support x j _ (ha i).1 hy),?_⟩
  intro he
  have h : y = x := he
  subst y
  exact Law.excise_avoids x j _ (ha i).1 hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
