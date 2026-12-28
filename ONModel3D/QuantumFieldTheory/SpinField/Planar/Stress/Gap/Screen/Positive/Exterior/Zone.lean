module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A two-component cut in an arbitrary finite graph containing the translated cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Critical.Cut (box_subset)
open XY.Current.Packing (neighborhood_move_subset)

variable {D : Finset Site} {L : ℕ} {y : Site}

def outer (D : Finset Site) (y : Site) (L : ℕ) := D \ move y (box (4*L))

def far (D : Finset Site) (y : Site) (L : ℕ) := D \ move y (box (8*L))

def domain (D : Finset Site) (y : Site) (L : ℕ) (b : Bool) :=
  if b then move y (box (4*L)) else outer D y L

def observed (D : Finset Site) (y : Site) (L : ℕ) (b : Bool) :=
  if b then move y (box L) else far D y L

def wall (y : Site) (L : ℕ) (b : Bool) :=
  if b then move y (cubeWall (4*L)) else move y (cubeWall (4*L + 1))

theorem moved_box (y : Site) {r s : ℕ} (h : r ≤ s) :
    move y (box r) ⊆ move y (box s) :=
  Finset.map_subset_map.mpr (box_subset h)

theorem moved_neighborhood (y : Site) (r : ℕ) :
    neighborhood (move y (box r)) ⊆ move y (box (r+1)) :=
  (neighborhood_move_subset y _).trans
    (Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box _))

theorem next_wall (y : Site) (r : ℕ) :
    move y (cubeWall (r+1)) = move y (box (r+1)) \ move y (box r) := by
  rw [cubeWall, Nat.add_sub_cancel, move, Finset.map_sdiff]
  rfl

private theorem outside_neighborhood (D : Finset Site) (y : Site) (L : ℕ) :
    neighborhood (outer D y L \ move y (cubeWall (4*L+1))) ∩ D ⊆ outer D y L := by
  let U := outer D y L \ move y (cubeWall (4*L+1))
  have sep {x : Site} (hx : x ∈ U) (hm : x ∈ move y (box (4*L+1))) : False := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    apply hb
    rw [next_wall]
    exact Finset.mem_sdiff.mpr ⟨hm, (Finset.mem_sdiff.mp ha).2⟩
  have hi {e : LatticeBond} (he : e ∈ incidentBonds U)
      (he' : e ∈ incidentBonds (move y (box (4*L)))) : False := by
    rcases mem_incident.mp he with h | h
    · exact sep h (moved_neighborhood y _ (endpoints_mem he').1)
    · exact sep h (moved_neighborhood y _ (endpoints_mem he').2)
  intro x hx
  obtain ⟨hm,hd⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨hd, fun h => ?_⟩
  rcases Finset.mem_union.mp hm with hv | he
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 h
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨e, he₀, rfl⟩ := Finset.mem_image.mp he
    exact hi he₀ (mem_incident.mpr (.inl h))
  · obtain ⟨e, he₀, rfl⟩ := Finset.mem_image.mp he
    exact hi he₀ (mem_incident.mpr (.inr h))

theorem outer_disjoint (D : Finset Site) (y : Site) (hL : 1 ≤ L) :
    Disjoint (far D y L) (move y (cubeWall (4*L+1))) := by
  rw [next_wall]
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2
    (moved_box y (by omega : 4*L+1 ≤ 8*L) (Finset.mem_sdiff.mp hy).1)

theorem family (hL : 1 ≤ L) (hy : move y (box (8*L)) ⊆ D) :
    Family D (domain D y L) (observed D y L) (wall y L) := by
  have hd : Disjoint (move y (box (4*L))) (outer D y L) :=
    Finset.disjoint_left.mpr fun _ hx hy' => (Finset.mem_sdiff.mp hy').2 hx
  constructor
  · rintro (_ | _)
    · exact Finset.sdiff_subset
    · exact (moved_box y (by omega)).trans hy
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · rintro (_ | _)
    · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (moved_box y (by omega))
    · exact moved_box y (by omega)
  · rintro (_ | _)
    · change move y (cubeWall (4*L+1)) ⊆ D \ move y (box (4*L))
      rw [next_wall]
      exact Finset.sdiff_subset_sdiff ((moved_box y (by omega)).trans hy) (Finset.Subset.refl _)
    · exact Finset.map_subset_map.mpr Finset.sdiff_subset
  · rintro (_ | _)
    · exact outer_disjoint D y hL
    · exact (Finset.disjoint_map _).mpr (cube_disjoint hL)
  · rintro (_ | _)
    · exact outside_neighborhood D y L
    · exact Finset.inter_subset_left.trans (moved_inside y (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end
