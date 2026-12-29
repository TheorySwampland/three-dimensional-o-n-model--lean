module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Wall

/-! Local lattice coordinates in a finite network. Only active exterior edges
are required to avoid the interior vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internalEmbedding)

def bondStart {Ω : Finset Site} (b : ↥(internalBonds Ω)) : ↥Ω :=
  ⟨b.val.1, (mem_internal.mp b.property).1⟩

def bondStop {Ω : Finset Site} (b : ↥(internalBonds Ω)) : ↥Ω :=
  ⟨target b.val, (mem_internal.mp b.property).2⟩

def Network.Joins {V E : Type} (G : Network V E) (e : E) (x y : V) : Prop :=
  (G.start e = x ∧ G.stop e = y) ∨ (G.start e = y ∧ G.stop e = x)

structure LatticeChart {V E : Type} (G : Network V E) (Ω : Finset Site) where
  vertex : ↥Ω ↪ V
  edge : ↥(internalBonds Ω) ↪ E
  ends : ∀ b : ↥(internalBonds Ω),
    G.Joins (edge b) (vertex (bondStart (Ω := Ω) b)) (vertex (bondStop (Ω := Ω) b))

abbrev Chart {V E : Type} (G : Network V E) (n : ℕ) :=
  LatticeChart G (box n)

namespace Chart

variable {V E : Type} {G : Network V E} {n : ℕ} (c : Chart G n)

def support : Finset E :=
  Finset.univ.map c.edge

variable [DecidableEq E]

def retained (A : Finset E) : Finset LatticeBond :=
  (Finset.univ.filter (fun b => c.edge b ∈ A)).map (internalEmbedding (box n))

def liftBonds (D : Finset LatticeBond) : Finset E :=
  (Finset.univ.filter (fun b : ↥(internalBonds (box n)) => b.val ∈ D)).map c.edge

def add (A : Finset E) (D : Finset LatticeBond) : Finset E :=
  A ∪ c.liftBonds D

omit [DecidableEq E] in
theorem mem_support (e : E) : e ∈ c.support ↔ ∃ b, c.edge b = e := by
  simp only [support, Finset.mem_map, Finset.mem_univ, true_and]

theorem retained_subset (A : Finset E) : c.retained A ⊆ internalBonds (box n) := by
  intro b hb
  obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hb
  exact e.property

theorem mem_retained (A : Finset E) (b : ↥(internalBonds (box n))) :
    b.val ∈ c.retained A ↔ c.edge b ∈ A := by
  change internalEmbedding (box n) b ∈ _ ↔ _
  simp [retained]

omit [DecidableEq E] in
theorem liftBonds_subset (D : Finset LatticeBond) : c.liftBonds D ⊆ c.support :=
  Finset.map_subset_map.mpr (Finset.filter_subset _ _)

omit [DecidableEq E] in
theorem mem_liftBonds (D : Finset LatticeBond) (b : ↥(internalBonds (box n))) :
    c.edge b ∈ c.liftBonds D ↔ b.val ∈ D := by
  simp [liftBonds]

theorem retained_add (A : Finset E) {D : Finset LatticeBond}
    (hD : D ⊆ internalBonds (box n)) :
    c.retained (c.add A D) = c.retained A ∪ D := by
  ext b
  by_cases hb : b ∈ internalBonds (box n)
  · let e : ↥(internalBonds (box n)) := ⟨b,hb⟩
    change e.val ∈ c.retained (c.add A D) ↔ e.val ∈ c.retained A ∪ D
    rw [Finset.mem_union, c.mem_retained, c.mem_retained, add, Finset.mem_union, c.mem_liftBonds]
  · have hA : b ∉ c.retained A := fun h => hb (c.retained_subset A h)
    have hB : b ∉ c.retained (c.add A D) := fun h => hb (c.retained_subset _ h)
    simp [hA,hB,show b ∉ D from fun h => hb (hD h)]

theorem add_sdiff_support (A : Finset E) (D : Finset LatticeBond) :
    c.add A D \ c.support = A \ c.support := by
  ext e
  simp only [add, Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨h,hn⟩ => ⟨h.resolve_right (fun hd => hn (c.liftBonds_subset D hd)),hn⟩,
    fun ⟨h,hn⟩ => ⟨Or.inl h,hn⟩⟩

variable [Fintype V] [DecidableEq V]

def outside : Finset V :=
  ((Finset.univ.filter (fun i : ↥(box n) => i.val ∈ box (n-1))).map c.vertex)ᶜ

omit [DecidableEq E] in
theorem outside_vertex (i : ↥(box n)) :
    c.vertex i ∈ c.outside ↔ i ∈ region (box n) (cubeWall n) := by
  simp [outside, mem_region, cubeWall, i.property]

def Sealed (A : Finset E) : Prop :=
  ∀ e ∈ A \ c.support, G.start e ∈ c.outside ∧ G.stop e ∈ c.outside

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
