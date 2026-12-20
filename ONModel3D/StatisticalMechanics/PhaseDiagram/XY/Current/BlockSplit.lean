module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyNetwork
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Prod

/-! Disjoint windows in a finite network. Each block retains the pairings
at its sites and exactly the bonds with both endpoints in the block.
The remaining coordinates, including all crossing bonds, are shared
exterior data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

structure Placement (Λ U V : Finset Site) (n : ℕ) where
  shift : Fin n → Site
  inner : U ⊆ Λ
  window : ∀ i, neighborhood (move (shift i) V) ⊆ U
  separated : Pairwise fun i j =>
    Disjoint (neighborhood (move (shift i) V)) (neighborhood (move (shift j) V))

namespace Placement

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)

theorem mem_window (i : Fin n) {x : Site} (hx : x ∈ V) :
    P.shift i + x ∈ neighborhood (move (P.shift i) V) :=
  subset_neighborhood _ ((mem_move _ _).mpr hx)

theorem mem_inner (i : Fin n) {x : Site} (hx : x ∈ V) : P.shift i + x ∈ U :=
  P.window i (P.mem_window i hx)

theorem index_eq {i j : Fin n} {x y : Site} (hx : x ∈ V) (hy : y ∈ V)
    (he : P.shift i + x = P.shift j + y) : i = j := by
  by_contra hn
  have hm := P.mem_window i hx
  rw [he] at hm
  exact Finset.disjoint_left.mp (P.separated hn) hm (P.mem_window j hy)

theorem bond_mem (i : Fin n) {e : LatticeBond} (he : e ∈ internalBonds V) :
    moveBond (P.shift i) e ∈ internalBonds Λ := by
  obtain ⟨ha,hb⟩ := mem_internal.mp he
  have ht : target (moveBond (P.shift i) e) = P.shift i + target e :=
    add_assoc _ _ _
  exact mem_internal.mpr ⟨P.inner (P.mem_inner i ha),ht.symm ▸ P.inner (P.mem_inner i hb)⟩

def site : (Fin n × ↥S) ↪ ↥U where
  toFun p := ⟨P.shift p.1 + p.2.val,P.mem_inner p.1 (hS p.2.property)⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : P.shift i + x.val = P.shift j + y.val := congrArg Subtype.val h
    have hij := P.index_eq (hS x.property) (hS y.property) he
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))

def bond : (Fin n × ↥(internalBonds S)) ↪ ↥(internalBonds Λ) where
  toFun p := ⟨moveBond (P.shift p.1) p.2.val,P.bond_mem p.1 (internal_mono hS p.2.property)⟩
  inj' := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    have he : moveBond (P.shift i) e.val = moveBond (P.shift j) f.val := congrArg Subtype.val h
    have hij := P.index_eq (i := i) (j := j) (hS (mem_internal.mp e.property).1)
      (hS (mem_internal.mp f.property).1) (congrArg Prod.fst he)
    subst j
    exact Prod.ext rfl (Subtype.ext ((moveBond _).injective he))

@[simp] theorem site_val (i : Fin n) (x : ↥S) :
    (P.site hS (i,x)).val = P.shift i + x.val := rfl

@[simp] theorem bond_val (i : Fin n) (e : ↥(internalBonds S)) :
    (P.bond hS (i,e)).val = moveBond (P.shift i) e.val := rfl

abbrev OuterSite := {x : ↥U // x ∉ Set.range (P.site hS)}

abbrev OuterBond := {e : ↥(internalBonds Λ) // e ∉ Set.range (P.bond hS)}

abbrev Outer := (P.OuterBond hS → BondTape) × (P.OuterSite hS → SitePair)

section Coordinates

variable {I J : Type} (j : I ↪ J)

open scoped Classical in
/-- Index an embedded family and the complement of its image. -/
def indices : I ⊕ {z : J // z ∉ Set.range j} ≃ J :=
  ((Equiv.ofInjective j j.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range j))

theorem indices_inl (i : I) : indices j (.inl i) = j i := rfl

theorem indices_inr (z : {z : J // z ∉ Set.range j}) : indices j (.inr z) = z.val := rfl

def separate (k : (Fin n × I) ↪ J) (Y : Type) :
    (J → Y) ≃ ({z : J // z ∉ Set.range k} → Y) × (Fin n → I → Y) :=
  ((((indices k).symm.arrowCongr (Equiv.refl Y)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodComm _ _)).trans ((Equiv.refl _).prodCongr (Equiv.curry _ _ _))

end Coordinates

def split : Region Λ U ≃ P.Outer hS × (Fin n → Region S S) :=
  (((separate (P.bond hS) BondTape).prodCongr (separate (P.site hS) SitePair)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    ((Equiv.refl _).prodCongr
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => RegionTape S)
        (fun _ => ↥S → SitePair)).symm)

theorem split_bond (z : Region Λ U) (i : Fin n) (e : ↥(internalBonds S)) :
    ((P.split hS z).2 i).1 e = z.1 (P.bond hS (i,e)) := rfl

theorem split_site (z : Region Λ U) (i : Fin n) (x : ↥S) :
    ((P.split hS z).2 i).2 x = z.2 (P.site hS (i,x)) := rfl

theorem split_outer_bond (z : Region Λ U) (e : P.OuterBond hS) :
    (P.split hS z).1.1 e = z.1 e.val := rfl

theorem split_outer_site (z : Region Λ U) (x : P.OuterSite hS) :
    (P.split hS z).1.2 x = z.2 x.val := rfl

theorem split_readRegion (ω : Network) (i : Fin n) :
    (P.split hS (readRegion Λ U ω)).2 i = readRegion S S (shiftNetwork (P.shift i) ω) := rfl

theorem split_symm_bond (u : P.Outer hS) (b : Fin n → Region S S)
    (i : Fin n) (e : ↥(internalBonds S)) :
    ((P.split hS).symm (u,b)).1 (P.bond hS (i,e)) = (b i).1 e :=
  congrArg (fun p => (p.2 i).1 e) ((P.split hS).apply_symm_apply (u,b))

theorem split_symm_site (u : P.Outer hS) (b : Fin n → Region S S) (i : Fin n) (x : ↥S) :
    ((P.split hS).symm (u,b)).2 (P.site hS (i,x)) = (b i).2 x :=
  congrArg (fun p => (p.2 i).2 x) ((P.split hS).apply_symm_apply (u,b))

theorem split_symm_outer_bond (u : P.Outer hS) (b : Fin n → Region S S) (e : P.OuterBond hS) :
    ((P.split hS).symm (u,b)).1 e.val = u.1 e :=
  congrArg (fun p => p.1.1 e) ((P.split hS).apply_symm_apply (u,b))

theorem split_symm_outer_site (u : P.Outer hS) (b : Fin n → Region S S) (x : P.OuterSite hS) :
    ((P.split hS).symm (u,b)).2 x.val = u.2 x :=
  congrArg (fun p => p.1.2 x) ((P.split hS).apply_symm_apply (u,b))

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
