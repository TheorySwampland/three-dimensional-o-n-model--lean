module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.StatisticalMechanics.Directional.Neighbor
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph

/-! Restrict a lattice fold to symmetric free regions. There is precisely
one positively indexed bond for each reflected unordered neighboring pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram XY

variable (F : Fold Site)

structure Lattice : Prop where
  step : ∀ (x : Site) (i : Fin 3), F.mirror (x + Pi.single i 1) ∈ Directional.adjacent (F.mirror x)
  cross : ∀ (x : Site) (i : Fin 3),
    F.commonSide x (x + Pi.single i 1) ∨ F.mirror x = x + Pi.single i 1

def region (r : ℕ) : Finset Site := box r ∪ (box r).image F.mirror

theorem covers (S : Finset Site) : ∀ᶠ r in atTop, S ⊆ F.region r :=
  (eventually_subset_box S).mono fun _ h => h.trans Finset.subset_union_left

theorem region_closed (r : ℕ) : ∀ x ∈ F.region r, F.mirror x ∈ F.region r := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    rw [F.involutive u]
    exact Finset.mem_union_left _ hu

variable {Λ : Finset Site} (h : ∀ x ∈ Λ, F.mirror x ∈ Λ)

def restrict : Fold ↥Λ where
  mirror x := ⟨F.mirror x.val,h _ x.property⟩
  level x := F.level x.val
  involutive x := Subtype.ext (F.involutive x.val)
  flip x := F.flip x.val
  fixed x hx := Subtype.ext (F.fixed x.val hx)

include h in
theorem mirror_bond (hL : F.Lattice) (e : ↥(Current.internalBonds Λ)) :
    ∃ f : ↥(Current.internalBonds Λ),
      s(f.val.1,target f.val) = s(F.mirror e.val.1,F.mirror (target e.val)) := by
  obtain ⟨hx,hy⟩ := Current.mem_internal.mp e.property
  obtain ⟨f,hf⟩ := Directional.mem_adjacent_iff.mp (hL.step e.val.1 e.val.2)
  have hmem : f ∈ Current.internalBonds Λ := by
    apply Current.mem_internal.mpr
    rcases hf with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [hs,ht]
      exact ⟨h _ hx,h _ hy⟩
    · rw [hs,ht]
      exact ⟨h _ hy,h _ hx⟩
  exact ⟨⟨f,hmem⟩,Sym2.eq_iff.mpr hf⟩

theorem restrict_energy (hL : F.Lattice) {β : ℝ} (hβ : 0 ≤ β) (z : ↥Λ → Circle) :
    energy (freeGraph hβ Λ) (z ∘ (F.restrict h).mirror) = energy (freeGraph hβ Λ) z := by
  choose reflect hr using F.mirror_bond h hL
  have hr' (e) : s((reflect e).val.1,target (reflect e).val) =
      Sym2.map F.mirror s(e.val.1,target e.val) := hr e
  have hr2 : Function.Involutive reflect := by
    intro e
    apply Subtype.ext
    apply Scalar.symEdge_injective
    dsimp only
    rw [hr',hr',Sym2.map_mk,Sym2.map_mk,F.involutive _,F.involutive _]
  unfold energy
  refine Fintype.sum_bijective reflect hr2.bijective _ _ fun e => ?_
  let g := freeGraph hβ Λ
  let T := (F.restrict h).mirror
  change β * re (z (T (g.left e)) / z (T (g.right e))) =
    β * re (z (g.left (reflect e)) / z (g.right (reflect e)))
  rcases Sym2.eq_iff.mp (hr e) with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [show g.left (reflect e) = T (g.left e) from Subtype.ext hs,
      show g.right (reflect e) = T (g.right e) from Subtype.ext ht]
  · rw [show g.left (reflect e) = T (g.right e) from Subtype.ext hs,
      show g.right (reflect e) = T (g.left e) from Subtype.ext ht,← inv_div,re_inv]

theorem compatible (hL : F.Lattice) {β : ℝ} (hβ : 0 ≤ β) :
    (F.restrict h).Compatible (freeGraph hβ Λ) where
  energy_eq := F.restrict_energy h hL hβ
  edge e := (hL.cross e.val.1 e.val.2).imp id (fun he => Subtype.ext he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold
end
