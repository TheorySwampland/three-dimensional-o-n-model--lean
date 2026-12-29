module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Linarith

/-! The physical annulus consists of the two cubical walls,
the intervening plane record, and the hidden sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open NonGaussian (betaChi)
open Recovery.Block.Compact.Cut (near inside)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open scoped Classical

variable {o x : Site} {t : ℕ}

def core (o : Site) (t : ℕ) : Finset Site := move o (box (8*t))

def ring (o : Site) (t : ℕ) : Finset Site :=
  zone o t \ (wall o (8*t) ∪ wall o (24*t))

def hidden (o : Site) (t : ℕ) : Finset Site := ring o t \ planeRecord o t

theorem mem_core : x ∈ core o t ↔ dist x o ≤ (8:ℝ)*t := by
  simp only [core, Stiffness.Walk.mem_ball, Nat.cast_mul, Nat.cast_ofNat]

theorem mem_ring : x ∈ ring o t ↔ (8:ℝ)*t < dist x o ∧ dist x o < 24*t := by
  simp only [ring, mem_sdiff, mem_zone, mem_union, mem_wall, Nat.cast_mul, Nat.cast_ofNat, not_or]
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (fun he => h.2.1 he.symm),lt_of_le_of_ne h.1.2 h.2.2⟩,
    fun h => ⟨⟨h.1.le,h.2.le⟩,h.1.ne',h.2.ne⟩⟩

theorem mem_planeRecord :
    x ∈ planeRecord o t ↔ x ∈ ring o t ∧ x 0 = 0 := by
  simp only [planeRecord, mem_filter, mem_zone, mem_ring]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2,h.1⟩⟩

theorem ring_subset_zone : ring o t ⊆ zone o t := sdiff_subset

theorem hidden_subset_ring : hidden o t ⊆ ring o t := sdiff_subset

theorem zone_subset_box : zone o t ⊆ move o (box (24*t)) :=
  filter_subset _ _

private theorem ring_margin (ht : 1 ≤ t) (hx : x ∈ ring o t) :
    (8:ℝ)*t+1 ≤ dist x o ∧ dist x o ≤ 24*t-1 := by
  have h := mem_ring.mp hx
  have hl : ¬dist x o < (8*t+1:ℕ) := by
    intro hd
    have hm := (dist_lt_radius (by omega : 1 ≤ 8*t+1)).mp hd
    have hc : x ∈ core o t := by simpa only [core,Nat.add_sub_cancel] using hm
    exact h.1.not_ge (mem_core.mp hc)
  have hu := Stiffness.Walk.mem_ball.mp
    ((dist_lt_radius (by omega : 1 ≤ 24*t)).mp (by push_cast; exact h.2))
  rw [Nat.cast_sub (by omega : 1 ≤ 24*t),Nat.cast_one] at hu
  push_cast at hl hu
  exact ⟨le_of_not_gt hl,hu⟩

/-- A site of the open annulus has all its nearest neighbours in the closed annulus. -/
theorem hidden_neighborhood (ht : 1 ≤ t) : neighborhood (hidden o t) ⊆ zone o t := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := near hx
  have h := ring_margin ht (hidden_subset_ring hy)
  have hu := dist_triangle x y o
  have hl := dist_triangle y x o
  rw [dist_comm y x] at hl
  exact mem_zone.mpr ⟨by linarith only [h.1,hxy,hl],by linarith only [h.2,hxy,hu]⟩

theorem core_neighborhood (ht : 1 ≤ t) : neighborhood (core o t) ⊆ core o t ∪ ring o t := by
  intro x hx
  by_cases hc : x ∈ core o t
  · exact mem_union_left _ hc
  obtain ⟨y,hy,hxy⟩ := near hx
  have h := dist_triangle x y o
  have hy' := mem_core.mp hy
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  exact mem_union_right _ (mem_ring.mpr ⟨lt_of_not_ge (fun hd => hc (mem_core.mpr hd)),
    by linarith only [h,hxy,hy',ht']⟩)

structure PhysicalRegion (o : Site) (t : ℕ) : Prop where
  hidden_neighbors : neighborhood (hidden o t) ⊆ zone o t
  core_neighbors : neighborhood (core o t) ⊆ core o t ∪ ring o t
  plane_inside : planeRecord o t ⊆ ring o t
  zone_eq : zone o t = (planeRecord o t ∪ wall o (24*t) ∪ wall o (8*t)) ∪ hidden o t
  ring_eq : ring o t = planeRecord o t ∪ hidden o t
  inner_inside : wall o (8*t) ⊆ core o t
  core_disjoint : Disjoint (core o t) (ring o t ∪ wall o (24*t))
  hidden_disjoint : Disjoint (hidden o t) (planeRecord o t ∪ wall o (24*t) ∪ wall o (8*t))
  updates : InRegion betaChi (zone o t) (Recovery.Block.Compact.Cut.law (collar o t))

/-- The physical domains for a single annulus. -/
theorem physical_region (o : Site) {t : ℕ} (ht : 1 ≤ t) : PhysicalRegion o t := by
  have hp : planeRecord o t ⊆ ring o t := fun _ hx => (mem_planeRecord.mp hx).1
  have h₈ : wall o (8*t) ⊆ zone o t := wall_subset_zone le_rfl (by omega)
  have h₂₄ : wall o (24*t) ⊆ zone o t := wall_subset_zone (by omega) le_rfl
  refine ⟨hidden_neighborhood ht,core_neighborhood ht,hp,?_,?_,?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      by_cases hu : x ∈ wall o (8*t)
      · exact mem_union_left _ (mem_union_right _ hu)
      by_cases hw : x ∈ wall o (24*t)
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw))
      by_cases hj : x ∈ planeRecord o t
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
      have hr := mem_sdiff.mpr ⟨hx,fun h => (mem_union.mp h).elim hu hw⟩
      exact mem_union_right _ (mem_sdiff.mpr ⟨hr,hj⟩)
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hx with hx|hx
        · exact (mem_union.mp hx).elim (fun h => ring_subset_zone (hp h)) (fun h => h₂₄ h)
        · exact h₈ hx
      · exact ring_subset_zone (hidden_subset_ring hx)
  · ext x
    constructor
    · intro hx
      by_cases h : x ∈ planeRecord o t
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    · exact fun hx => (mem_union.mp hx).elim (fun h => hp h) (fun h => hidden_subset_ring h)
  · intro x hx
    apply mem_core.mpr
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (mem_wall.mp hx).le
  · apply disjoint_left.mpr
    intro x hx hy
    have hc := mem_core.mp hx
    rcases mem_union.mp hy with hh|hh
    · exact (mem_ring.mp hh).1.not_ge hc
    · have h := mem_wall.mp hh
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
      push_cast at h
      linarith only [hc,h,ht']
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hr,hp⟩ := mem_sdiff.mp hx
    have hw := (mem_sdiff.mp hr).2
    rcases mem_union.mp hy with hy|hy
    · exact (mem_union.mp hy).elim hp (fun h => hw (mem_union_right _ h))
    · exact hw (mem_union_left _ hy)
  · have hf : FreeExterior (Recovery.Block.Compact.Cut.law (collar o t)) (collar o t) :=
      FreeExterior.finite (Subset.refl _) _
    exact hf.region (inside ht)

theorem zone_subset_later_core (o : Site) (h : ℕ) {j i : ℕ} (hji : j < i) :
    zone o (scale h j) ⊆ core o (scale h i) := by
  intro x hx
  have hstep : 32*(scale h j:ℝ) ≤ scale h i := by exact_mod_cast scale_step h hji
  have hnonneg : 0 ≤ (scale h j:ℝ) := Nat.cast_nonneg _
  exact mem_core.mpr (by linarith only [(mem_zone.mp hx).2,hstep,hnonneg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
