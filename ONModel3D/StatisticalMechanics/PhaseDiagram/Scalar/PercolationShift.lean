module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Percolation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bridge

/-! Translations of support graphs, their deleted edges and the three-branch event.
See scalar-phase §4.2–4.4. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Branch

theorem support_shift (z : Site) (ω : Net) (e : LatticeBond) :
    e ∈ support (shiftNet z ω) ↔ moveEdge z e ∈ support ω := Iff.rfl

theorem adj_shift (z : Site) (ω : Net) (x y : Site) :
    (network (shiftNet z ω)).Adj x y ↔ (network ω).Adj (z + x) (z + y) := by
  rw [network, network, graph_adj, graph_adj]
  conv_rhs => rw [← (moveEdge z).exists_congr_right]
  simp only [support_shift, moveEdge_target, show ∀ e, (moveEdge z e).1 = z + e.1 from
    fun _ => rfl, add_right_inj]

def network_iso (z : Site) (ω : Net) : network (shiftNet z ω) ≃g network ω where
  toEquiv := Equiv.addLeft z
  map_rel_iff' := (adj_shift z ω _ _).symm

def delete_iso (z : Site) (ω : Net) (a b : Site) :
    (network (shiftNet z ω)).deleteEdges {s(a,b)} ≃g
      (network ω).deleteEdges {s(z+a,z+b)} where
  toEquiv := Equiv.addLeft z
  map_rel_iff' := by
    intro x y
    change ((network ω).deleteEdges _).Adj (z + x) (z + y) ↔ _
    simp only [SimpleGraph.deleteEdges_adj, adj_shift, Set.mem_singleton_iff, Sym2.eq_iff,
      add_right_inj]

theorem InfiniteAt.map {G H : SimpleGraph Site} {x : Site} (h : InfiniteAt G x) (e : G ≃g H) :
    InfiniteAt H (e x) :=
  Set.infinite_of_injOn_mapsTo e.toEquiv.injective.injOn
    (fun _ hy => SimpleGraph.Reachable.map e.toHom hy) h

theorem infiniteAt_iso {G H : SimpleGraph Site} (e : G ≃g H) (x : Site) :
    InfiniteAt G x ↔ InfiniteAt H (e x) := by
  refine ⟨fun h => h.map e, fun h => ?_⟩
  simpa using h.map e.symm

theorem reachable_shift (z : Site) (ω : Net) (x y : Site) :
    (network (shiftNet z ω)).Reachable x y ↔ (network ω).Reachable (z + x) (z + y) :=
  (SimpleGraph.Iso.reachable_iff (φ := network_iso z ω)).symm

theorem infiniteAt_shift (z : Site) (ω : Net) (x : Site) :
    InfiniteAt (network (shiftNet z ω)) x ↔ InfiniteAt (network ω) (z + x) :=
  infiniteAt_iso (network_iso z ω) x

theorem reachable_delete_shift (z : Site) (ω : Net) (a b x y : Site) :
    ((network (shiftNet z ω)).deleteEdges {s(a,b)}).Reachable x y ↔
      ((network ω).deleteEdges {s(z+a,z+b)}).Reachable (z + x) (z + y) :=
  (SimpleGraph.Iso.reachable_iff (φ := delete_iso z ω a b)).symm

theorem infiniteAt_delete_shift (z : Site) (ω : Net) (a b x : Site) :
    InfiniteAt ((network (shiftNet z ω)).deleteEdges {s(a,b)}) x ↔
      InfiniteAt ((network ω).deleteEdges {s(z+a,z+b)}) (z + x) :=
  infiniteAt_iso (delete_iso z ω a b) x

theorem mark_shift (z : Site) (ω : Net) (x y : Site) :
    Mark (network (shiftNet z ω)) x y ↔ Mark (network ω) (z + x) (z + y) := by
  simp only [Mark, adj_shift, infiniteAt_delete_shift, reachable_delete_shift]

theorem measurableSet_mark (x y : Site) : MeasurableSet {ω | Mark (network ω) x y} := by
  simp only [Mark, Set.ofPred_and]
  exact (measurableSet_network_adj x y).inter
    ((measurableSet_delete_infiniteAt _ x).inter
      ((measurableSet_delete_infiniteAt _ y).inter (measurableSet_delete_reachable _ x y).compl))

theorem Three.map {G H : SimpleGraph Site} {D B : Set Site} (h : Three G D)
    (e : G ≃g H) (he : Set.BijOn e D B) : Three H B := by
  obtain ⟨hc, u, hu, b, hb, hs⟩ := h
  let f := e.induce (he.compl e.toEquiv.bijective)
  refine ⟨(e.induce he).connected_iff.mp hc, e u, he.mapsTo hu, f ∘ b, fun k =>
    ⟨(hb k).1.map e.toHom, ?_⟩, ?_⟩
  · refine Set.infinite_of_injOn_mapsTo e.toEquiv.injective.injOn ?_ (hb k).2
    rintro y ⟨hx, hy, hy'⟩
    exact ⟨(f (b k)).property, (f ⟨y, hy⟩).property, hy'.map f.toHom⟩
  · exact fun k l hkl hh => hs k l hkl ((SimpleGraph.Iso.reachable_iff (φ := f)).mp hh)

theorem three_shift (z : Site) (ω : Net) (D : Finset Site) :
    Three (network (shiftNet z ω)) (D : Set Site) ↔
      Three (network ω) (move z D : Set Site) := by
  let e := network_iso z ω
  have he : Set.BijOn e (D : Set Site) (move z D : Set Site) := by
    refine ⟨fun x hx => (mem_move z x).mpr hx, e.toEquiv.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨x, hx, rfl⟩
  exact ⟨fun h => h.map e he, fun h => h.map e.symm (e.bijOn_symm.mpr he)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
