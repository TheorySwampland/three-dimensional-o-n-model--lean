module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Blocks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # A grid of candidate field blocks in the middle annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

def center (L : ℕ) (i : Site) : Site := L • i

def tile (L : ℕ) (x : Site) : Site := fun i => x i / (L : ℤ)

def zone (R L : ℕ) := box (5*R) \ box (2*R + 16*L)

def sites (R L : ℕ) := (zone R L).image (tile L)

@[irreducible] def reach : ℕ := 64

def neighbors (i : Site) := move i (box reach)

def active (L : ℕ) (S : Finset Site) (x : Site) : Prop :=
  ∃ i ∈ S, x ∈ move (center L i) (box L)

theorem norm_center (L : ℕ) (i : Site) : ‖center L i‖ = L * ‖i‖ := by
  unfold center
  rw [← dist_zero_right, ← natCast_zsmul i L, QFTInfra.LatticeMaximalCorrelation.dist_zsmul_zero]
  simp

theorem dist_center (L : ℕ) (i j : Site) :
    dist (center L i) (center L j) = L * dist i j := by
  rw [dist_eq_norm, dist_eq_norm i j, ← norm_center]
  exact congrArg norm (smul_sub L i j).symm

theorem mem_move_box : x ∈ move i (box L) ↔ dist x i ≤ L := by
  rw [Thin.mem_move_iff, mem_box_norm, dist_eq_norm]

theorem tile_interval (hr : 0 < r) (n : ℤ) :
    (r:ℤ) * (n / (r:ℤ)) ≤ n ∧ n < (r:ℤ) * (n / (r:ℤ)) + r := by
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
  have h₁ := Int.emod_nonneg n hr'.ne'
  have h₂ := Int.emod_lt_of_pos n hr'
  have h₃ := Int.emod_add_mul_ediv n (r:ℤ)
  omega

theorem tile_mem (hL : 0 < L) (x : Site) : x ∈ move (center L (tile L x)) (box L) := by
  rw [Thin.mem_move_iff, box_mem_iff]
  intro a
  rw [Pi.sub_apply, center, Pi.smul_apply, nsmul_eq_mul, tile]
  have := tile_interval hL (x a)
  omega

theorem cover (hL : 0 < L) (hx : x ∈ zone R L) :
    ∃ i ∈ sites R L, x ∈ move (center L i) (box L) :=
  ⟨_, Finset.mem_image_of_mem _ hx, tile_mem hL x⟩

theorem neighbors_self (i : Site) : i ∈ neighbors i :=
  by rw [neighbors, mem_move_box, dist_self]; positivity

theorem move_symm (i j : Site) (r : ℕ) (h : j ∈ move i (box r)) : i ∈ move j (box r) := by
  rw [mem_move_box] at h ⊢
  rwa [dist_comm]

theorem neighbors_symm (i j : Site) (h : j ∈ neighbors i) : i ∈ neighbors j := by
  rw [neighbors] at h ⊢
  exact move_symm _ _ _ h

theorem neighbors_card (i : Site) : (neighbors i).card = 129^3 := by
  rw [neighbors, move, Finset.card_map, box_card, reach]

def states (R L : ℕ) := Blocks.family (sites R L) neighbors

theorem separated (hS : S ∈ states R L) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hL : 0 < L) : 64 * L < dist (center L i) (center L j) := by
  have hh : 64 < dist j i := by
    have := (Blocks.mem_family.mp hS).2 _ hi _ hj hne
    rw [neighbors, mem_move_box, reach] at this
    exact_mod_cast lt_of_not_ge this
  rw [dist_center, dist_comm, mul_comm (64:ℝ)]
  exact mul_lt_mul_of_pos_left hh (by positivity)

theorem zone_norm :
    x ∈ zone R L ↔ 2 * R + 16 * (L:ℝ) < ‖x‖ ∧ ‖x‖ ≤ 5 * (R:ℝ) := by
  rw [zone, Finset.mem_sdiff, mem_box_norm, mem_box_norm, not_le, and_comm]
  push_cast
  rfl

theorem norm_site (hL : 0 < L) (hi : i ∈ sites R L) :
    2 * R + 15 * (L:ℝ) < ‖center L i‖ ∧ ‖center L i‖ ≤ 5 * R + (L:ℝ) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  have hh := mem_move_box.mp (tile_mem hL x)
  have hb := abs_norm_sub_norm_le x (center L (tile L x))
  rw [dist_eq_norm] at hh
  obtain ⟨hl, hu⟩ := abs_le.mp (hb.trans hh)
  obtain ⟨hx₁, hx₂⟩ := zone_norm.mp hx
  constructor <;> linarith

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
