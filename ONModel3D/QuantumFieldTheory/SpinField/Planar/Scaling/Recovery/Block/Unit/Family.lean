module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated

/-! For each member of a finite separated family, retain every
other member and one additional remote observation as a single
record. All members have a common positive gap. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {I : Type} {D : I → Set (Point 2)} {E : Set (Point 2)} {a : ℕ → Spacing}

def others (D : I → Set (Point 2)) (E : Set (Point 2)) (i : I) :=
  E ∪ ⋃ j : {j // j ≠ i}, D j.val

theorem preimage_others (D : I → Set (Point 2)) (E : Set (Point 2))
    (b : Spacing) (i : I) :
    location b ⁻¹' others D E i =
      (location b ⁻¹' E) ∪ ⋃ j : {j // j ≠ i}, location b ⁻¹' D j.val := by
  rw [others,Set.preimage_union,Set.preimage_iUnion]

variable [Finite I]

theorem disjoint_others (hd : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (he : ∀ i, Disjoint (closure (D i)) (closure E)) (i : I) :
    Disjoint (closure (D i)) (closure (others D E i)) := by
  have hs : others D E i ⊆ closure E ∪ ⋃ j : {j // j ≠ i}, closure (D j.val) :=
    Set.union_subset_union subset_closure (Set.iUnion_mono fun _ => subset_closure)
  have hu := closure_minimal hs
    (isClosed_closure.union (isClosed_iUnion_of_finite fun _ => isClosed_closure))
  exact (Set.disjoint_union_right.mpr ⟨he i,
    Set.disjoint_iUnion_right.mpr fun j => hd j.property.symm⟩).mono_right hu

theorem common (hs : ∀ i, Rectangular (D i))
    (hd : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (he : ∀ i, Disjoint (closure (D i)) (closure E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ x ∈ D i, ∀ y ∈ others D E i, δ ≤ dist x y := by
  choose d hp hu using fun i => (hs i).separated (disjoint_others hd he i)
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ d i :=
    eventually_all.mpr fun i =>
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) from tendsto_id.mono_left
        nhdsWithin_le_nhds).eventually_le_const (hp i)
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and hh).exists
  exact ⟨δ,hδ,fun i x hx y hy => (h i).trans (hu i x hx y hy)⟩

theorem family_gap (ha : Vanishing a) (hs : ∀ i, Rectangular (D i))
    (hd : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (he : ∀ i, Disjoint (closure (D i)) (closure E)) (i : I) :
    Distance.Gap (fun j => location (a j) ⁻¹' D i)
      (fun j => (location (a j) ⁻¹' E) ∪
        ⋃ k : {k // k ≠ i}, location (a j) ⁻¹' D k.val) := by
  have h := (hs i).gap ha (disjoint_others hd he i)
  simpa only [preimage_others] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
