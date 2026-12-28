module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Sample
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! Small cells are partitioned into blocks with k cells along each
coordinate. Two retained blocks cannot touch. All potential trial
supports remain in the fixed region before either draw is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics MeasureTheory ProbabilityTheory
open NonGaussian.Encounter (cube mem_cube cube_card)
open Stress.Fixed.Gap.Screen.Blocks

variable {c x y : Site} {R r k w : ℕ} {J D B U V : Finset Site}

def blocks (r k : ℕ) (U : Finset Site) := U.image (cell (r*k))

def neighbors {B : Finset Site} (i : ↥B) :=
  univ.filter fun j : ↥B => j.val ∈ move i.val (box 1)

theorem neighbor_iff (i j : ↥B) : j ∈ neighbors i ↔ dist j.val i.val ≤ 1 := by
  simp only [neighbors, mem_filter, mem_univ, true_and, Bridge.in_cube, Nat.cast_one]

theorem neighbor_self (i : ↥B) : i ∈ neighbors i := by
  simp [neighbor_iff]

theorem neighbor_symm (i j : ↥B) (h : j ∈ neighbors i) : i ∈ neighbors j :=
  (neighbor_iff _ _).mpr ((dist_comm _ _).trans_le ((neighbor_iff _ _).mp h))

theorem neighbor_card (i : ↥B) : (neighbors i).card ≤ 27 := by
  refine le_trans (b := (move i.val (box 1)).card)
    (card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      Subtype.val_injective.injOn) ?_
  rw [move,card_map,PhaseDiagram.Pressure.box_card]
  decide

def choices (k : ℕ) {B : Finset Site} (i : ↥B) := cube (corner k i.val) k

theorem choices_nonempty (hk : 0 < k) (i : ↥B) : (choices k i).Nonempty := by
  rw [← card_pos,choices,cube_card]
  positivity

abbrev Sample (k : ℕ) (B : Finset Site) :=
  Selection.Sample (neighbors (B := B)) (choices k)

def location (r : ℕ) (ω : Sample k B) (i : ↥B) := corner r (ω.2 i).val

theorem location_cell (hr : 0 < r) (ω : Sample k B) (i : ↥B) :
    cell r (location r ω i) = (ω.2 i).val :=
  cell_corner hr _

theorem location_block (hr : 0 < r) (hk : 0 < k) (ω : Sample k B) (i : ↥B) :
    cell (r*k) (location r ω i) = i.val := by
  rw [← cell_comp,location_cell hr]
  exact (cell_iff hk).mpr (ω.2 i).property

/-- Retain only small cells meeting the prescribed allowed set. -/
def kept (r : ℕ) (V : Finset Site) (ω : Sample k B) :=
  ω.1.val.filter fun i => (ω.2 i).val ∈ V.image (cell r)

def observed (r : ℕ) (V : Finset Site) (ω : Sample k B) :=
  (kept r V ω).biUnion fun i => move (location r ω i) (box r)

theorem support (hr : 0 < r) (hk : 0 < k) {g : Gap c R D}
    (hm : 32 * (w:ℝ) ≤ g.width * R) (hs : r*k ≤ w)
    (ω : Sample k (blocks r k (core g J w))) (i : ↥(blocks r k (core g J w))) :
    move (location r ω i) (box w) ⊆ region g J w := by
  intro y hy
  obtain ⟨z,hz,he⟩ := mem_image.mp i.property
  have hd := cell_dist (Nat.mul_pos hr hk) (he.trans (location_block hr hk ω i).symm)
  have hc : ((r*k:ℕ) : ℝ) ≤ w := by exact_mod_cast hs
  exact nearby hm hz ((dist_triangle _ _ _).trans
    ((add_le_add (hd.trans hc) ((dist_comm _ _).trans_le (Bridge.in_cube.mp hy))).trans
      (two_mul _).ge))

theorem subset (hr : 0 < r) (hk : 0 < k) {g : Gap c R D}
    (hm : 32 * (w:ℝ) ≤ g.width * R) (hs : r*k ≤ w)
    (V : Finset Site) (ω : Sample k (blocks r k (core g J w))) :
    observed r V ω ⊆ region g J w := by
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact support hr hk hm hs ω i (Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hi).trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ hk).trans hs))))

private theorem cell_near (hr : 0 < r) (h : dist x y ≤ r) :
    dist (cell r x) (cell r y) ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  have hu := (dist_pi_le_iff (Nat.cast_nonneg _)).mp h i
  rw [Int.dist_eq] at hu ⊢
  have hd : |x i - y i| ≤ (r:ℤ) := by exact_mod_cast hu
  have hx := mem_cube.mp ((cell_iff hr).mp (rfl : cell r x = cell r x)) i
  have hy := mem_cube.mp ((cell_iff hr).mp (rfl : cell r y = cell r y)) i
  unfold corner at hx hy
  have ha : 0 < (r:ℤ) := by positivity
  suffices |cell r x i - cell r y i| < (2:ℤ) by
    exact_mod_cast (show |cell r x i - cell r y i| ≤ 1 by omega)
  rw [abs_lt]
  constructor
  · apply (mul_lt_mul_iff_left₀ ha).mp
    linarith only [hx,hy,(abs_le.mp hd).1]
  · apply (mul_lt_mul_iff_left₀ ha).mp
    linarith only [hx,hy,(abs_le.mp hd).2]

theorem separated (hr : 0 < r) (hk : 0 < k) (ω : Sample k B)
    {i j : ↥B} (hi : i ∈ kept r V ω) (hj : j ∈ kept r V ω) (hne : i ≠ j) :
    ((r*k:ℕ) : ℝ) < dist (location r ω i) (location r ω j) := by
  refine lt_of_not_ge fun h => ?_
  have hd := cell_near (Nat.mul_pos hr hk) h
  rw [location_block hr hk, location_block hr hk] at hd
  exact (mem_family.mp ω.1.property).2 j (mem_filter.mp hj).1 i
    (mem_filter.mp hi).1 hne.symm ((neighbor_iff _ _).mpr hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
