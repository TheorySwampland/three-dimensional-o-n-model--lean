module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockSplit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyLocal

/-! Every exterior coordinate in a translated window belongs to the
common complement. In particular each interface can be read before the
interiors are chosen. The reconstructed site record agrees with the one
in the complete region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

theorem readRegion_surjective (Λ U : Finset Site) : Function.Surjective (readRegion Λ U) := by
  rintro ⟨u,w⟩
  let j : ↥U ↪ Site := Function.Embedding.subtype _
  let t : LatticeBond → BondTape := fun _ => ⟨0,Fin.elim0⟩
  let p : Site → SitePair := fun _ => emptyPair
  refine ⟨(Function.extend (internalEmbedding Λ) u t,Function.extend j w p),Prod.ext ?_ ?_⟩
  · exact funext fun e => (internalEmbedding Λ).injective.extend_apply u t e
  · exact funext fun x => j.injective.extend_apply w p x

namespace Placement

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)

def outerSite (i : Fin n) (x : ↥V) (hx : x.val ∉ S) : P.OuterSite hS :=
  ⟨⟨P.shift i + x.val,P.mem_inner i x.property⟩,by
    rintro ⟨⟨j,y⟩,h⟩
    have he : P.shift j + y.val = P.shift i + x.val := congrArg Subtype.val h
    have hj := P.index_eq (hS y.property) x.property he
    subst j
    exact hx ((add_left_cancel he) ▸ y.property)⟩

def outerBond (i : Fin n) (e : ↥(internalBonds V)) (he : e.val ∉ internalBonds S) :
    P.OuterBond hS :=
  ⟨⟨moveBond (P.shift i) e.val,P.bond_mem i e.property⟩,by
    rintro ⟨⟨j,f⟩,h⟩
    have hm : moveBond (P.shift j) f.val = moveBond (P.shift i) e.val := congrArg Subtype.val h
    have hj := P.index_eq (i := j) (j := i) (hS (mem_internal.mp f.property).1)
      (mem_internal.mp e.property).1 (congrArg Prod.fst hm)
    subst j
    exact he (((moveBond _).injective hm) ▸ f.property)⟩

@[simp] theorem outerSite_val (i : Fin n) (x : ↥V) (hx : x.val ∉ S) :
    (P.outerSite hS i x hx).val.val = P.shift i + x.val := rfl

@[simp] theorem outerBond_val (i : Fin n) (e : ↥(internalBonds V)) (he : e.val ∉ internalBonds S) :
    (P.outerBond hS i e he).val.val = moveBond (P.shift i) e.val := rfl

theorem outerSite_readRegion (i : Fin n) (x : ↥V) (hx : x.val ∉ S) (ω : Network) :
    (P.split hS (readRegion Λ U ω)).1.2 (P.outerSite hS i x hx) =
      (shiftNetwork (P.shift i) ω).2 x.val := rfl

theorem outerBond_readRegion (i : Fin n) (e : ↥(internalBonds V)) (he : e.val ∉ internalBonds S)
    (ω : Network) :
    (P.split hS (readRegion Λ U ω)).1.1 (P.outerBond hS i e he) =
      (shiftNetwork (P.shift i) ω).1 e.val := rfl

variable (hV : neighborhood S ⊆ V)

def interface (i : Fin n) (u : P.Outer hS) : Interface S := fun e =>
  u.1 (P.outerBond hS i
    ⟨e.val,incident_internal_of_neighborhood hV (Finset.mem_sdiff.mp e.property).1⟩
    (Finset.mem_sdiff.mp e.property).2)

theorem interface_readRegion (i : Fin n) (ω : Network) :
    P.interface hS hV i (P.split hS (readRegion Λ U ω)).1 =
      readInterface S (shiftNetwork (P.shift i) ω) := rfl

theorem regionSiteTape_split (h : incidentBonds U ⊆ internalBonds Λ) (z : Region Λ U)
    (i : Fin n) (x : ↥S) :
    regionSiteTape h (P.site hS (i,x)) z.1 =
      boxSiteTape x (joinTape (P.interface hS hV i (P.split hS z).1) ((P.split hS z).2 i).1) := by
  obtain ⟨ω,rfl⟩ := readRegion_surjective Λ U z
  rw [regionSiteTape_read,P.interface_readRegion,P.split_readRegion,boxSiteTape_read]
  exact (siteTape_shift x.val (P.shift i) ω.1).symm

theorem regionSiteTape_split_symm (h : incidentBonds U ⊆ internalBonds Λ)
    (u : P.Outer hS) (b : Fin n → Region S S) (i : Fin n) (x : ↥S) :
    regionSiteTape h (P.site hS (i,x)) ((P.split hS).symm (u,b)).1 =
      boxSiteTape x (joinTape (P.interface hS hV i u) (b i).1) := by
  rw [P.regionSiteTape_split hS hV,Equiv.apply_symm_apply]

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
