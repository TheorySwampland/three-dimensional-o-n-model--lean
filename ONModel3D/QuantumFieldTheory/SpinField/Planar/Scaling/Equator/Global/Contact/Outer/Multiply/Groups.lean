module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Complex.Basic

/-! Group small disjoint compact pieces on the two sides of a
separated pair of compact sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Set Metric Bornology

/-- The width of the pieces can be chosen before the family is given. -/
theorem groups {C Z : Set ℂ} (hC : IsCompact C) (hZ : IsCompact Z) (hCZ : Disjoint C Z) :
    ∃ δ > 0, ∀ {I : Type} [Finite I] (K : I → Set ℂ), (∀ i, IsCompact (K i)) →
      (Pairwise fun i j => Disjoint (K i) (K j)) → (∀ i, diam (K i) < δ) →
      ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsBounded U ∧ IsBounded V ∧
        Disjoint (closure U) (closure V) ∧ C ⊆ U ∧ Z ⊆ V ∧ ∀ i, K i ⊆ U ∨ K i ⊆ V := by
  obtain ⟨δ,hδ,hsep⟩ := hCZ.exists_cthickenings hC hZ.isClosed
  refine ⟨δ,hδ,?_⟩
  intro I _ K hK hd hwidth
  classical
  let J := {i : I // (K i ∩ C).Nonempty}
  let L := {i : I // ¬ (K i ∩ C).Nonempty}
  let U₀ := C ∪ ⋃ i : J, K i
  let V₀ := Z ∪ ⋃ i : L, K i
  have hU : IsCompact U₀ := hC.union (isCompact_iUnion fun i : J => hK i)
  have hV : IsCompact V₀ := hZ.union (isCompact_iUnion fun i : L => hK i)
  have hd₀ : Disjoint U₀ V₀ := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp hCZ hx hy
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact j.property ⟨x,hj,hx⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨y,hyK,hyC⟩ := i.property
      have he : dist x y < δ := (dist_le_diam_of_mem (hK i).isBounded hi hyK).trans_lt (hwidth i)
      exact Set.disjoint_left.mp hsep
        (thickening_subset_cthickening δ C (mem_thickening_iff.mpr ⟨y,hyC,he⟩))
        (thickening_subset_cthickening δ Z (self_subset_thickening hδ Z hy))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      have hij : i.val ≠ j.val := fun he => j.property (he ▸ i.property)
      exact Set.disjoint_left.mp (hd hij) hi hj
  obtain ⟨ε,hε,hsep'⟩ := hd₀.exists_cthickenings hU hV.isClosed
  have hiU := self_subset_thickening hε U₀
  have hiV := self_subset_thickening hε V₀
  refine ⟨thickening ε U₀,thickening ε V₀,isOpen_thickening,isOpen_thickening,
    hU.isBounded.thickening,hV.isBounded.thickening,
    hsep'.mono (closure_thickening_subset_cthickening _ _) (closure_thickening_subset_cthickening _ _),
    subset_union_left.trans hiU,subset_union_left.trans hiV,?_⟩
  intro i
  by_cases hi : (K i ∩ C).Nonempty
  · exact Or.inl fun _ hx => hiU (Or.inr (mem_iUnion.mpr ⟨(⟨i,hi⟩ : J),hx⟩))
  · exact Or.inr fun _ hx => hiV (Or.inr (mem_iUnion.mpr ⟨(⟨i,hi⟩ : L),hx⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
