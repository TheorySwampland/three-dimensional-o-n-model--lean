module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! Nearest-neighbour paths inside a set of lattice sites, their components,
and paths from one site to another in the whole lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {A B : Set Site} {x y z : Site} {i : Fin 3}

/-- The bonds with both ends in a set of sites. -/
def within (A : Set Site) : Set LatticeBond := {e | e.1 ∈ A ∧ target e ∈ A}

/-- Nearest-neighbour steps between the sites of a set. -/
abbrev linked (A : Set Site) : SimpleGraph Site := Scalar.graph (within A)

/-- The sites which a nearest-neighbour path in the set reaches. -/
def cluster (A : Set Site) (x : Site) : Set Site := {y | (linked A).Reachable x y}

/-- Any two sites of the set are joined by a nearest-neighbour path in it. -/
def Joined (A : Set Site) : Prop := ∀ x ∈ A, ∀ y ∈ A, (linked A).Reachable x y

theorem linked_adj : (linked A).Adj x y ↔
    x ∈ A ∧ y ∈ A ∧ ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := by
  rw [Scalar.graph_adj]
  constructor
  · rintro ⟨⟨u,i⟩, ⟨hu,hv⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hu, hv, i, .inl rfl⟩
    · exact ⟨hv, hu, i, .inr rfl⟩
  · rintro ⟨hx, hy, i, rfl | rfl⟩
    · exact ⟨(x,i), ⟨hx,hy⟩, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨(y,i), ⟨hy,hx⟩, .inr ⟨rfl,rfl⟩⟩

theorem linked_step (hx : x ∈ A) (hy : x + Pi.single i 1 ∈ A) :
    (linked A).Adj x (x + Pi.single i 1) := linked_adj.mpr ⟨hx, hy, i, .inl rfl⟩

theorem linked_mono (h : A ⊆ B) : linked A ≤ linked B :=
  Scalar.graph_mono fun _ he => ⟨h he.1, h he.2⟩

theorem reachable_mem (h : (linked A).Reachable x y) (hx : x ∈ A) : y ∈ A := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hs _ => exact (linked_adj.mp hs).2.1

theorem reachable_inside {P : Set Site} (h : (linked A).Reachable x y) (hx : x ∈ P)
    (hs : ∀ u ∈ P, ∀ v, (linked A).Adj u v → v ∈ P) : y ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hs' ih => exact hs _ ih _ hs'

theorem mem_cluster_self (A : Set Site) (x : Site) : x ∈ cluster A x :=
  SimpleGraph.Reachable.rfl

theorem cluster_eq (h : y ∈ cluster A x) : cluster A y = cluster A x :=
  Set.ext fun _ => ⟨fun hz => SimpleGraph.Reachable.trans h hz,
    fun hz => (SimpleGraph.Reachable.symm h).trans hz⟩

theorem cluster_subset (hx : x ∈ A) : cluster A x ⊆ A := fun _ hy => reachable_mem hy hx

theorem cluster_mono (h : A ⊆ B) (x : Site) : cluster A x ⊆ cluster B x :=
  fun _ hy => SimpleGraph.Reachable.mono (linked_mono h) hy

theorem cluster_outside (hx : x ∉ A) : cluster A x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_cluster_self A x, fun y hy => ?_⟩
  exact reachable_inside (P := {x}) hy rfl fun u hu v hv =>
    (hx (hu ▸ (linked_adj.mp hv).1)).elim

/-- A path stays in its own component. -/
theorem cluster_joined (A : Set Site) (x : Site) : Joined (cluster A x) := by
  have h {y : Site} (hy : (linked A).Reachable x y) :
      (linked (cluster A x)).Reachable x y := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact .rfl
    | @tail u v hu hv ih =>
      have hu' : u ∈ cluster A x := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hu
      have hv' : v ∈ cluster A x := SimpleGraph.Reachable.trans hu' hv.reachable
      obtain ⟨_, _, hi⟩ := linked_adj.mp hv
      exact ih.trans (linked_adj.mpr ⟨hu', hv', hi⟩).reachable
  exact fun y hy z hz => (h hy).symm.trans (h hz)

theorem Joined.subset_cluster (h : Joined A) (hx : x ∈ A) (hs : A ⊆ B) : A ⊆ cluster B x :=
  fun y hy => (h x hx y hy).mono (linked_mono hs)

theorem joined_univ : Joined Set.univ := by
  have h (x : Site) : (linked Set.univ).connectedComponentMk x =
      (linked Set.univ).connectedComponentMk 0 :=
    constant_of_add_step _ (fun x i => SimpleGraph.ConnectedComponent.sound
      (linked_step (Set.mem_univ x) (Set.mem_univ _)).reachable.symm) x
  exact fun x _ y _ => SimpleGraph.ConnectedComponent.exact ((h x).trans (h y).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
