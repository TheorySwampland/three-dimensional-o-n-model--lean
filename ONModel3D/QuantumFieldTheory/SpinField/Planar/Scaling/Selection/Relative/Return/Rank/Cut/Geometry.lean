module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import Mathlib.Tactic.Linarith

/-! The observation annuli and their cut collars are disjoint at
successive scales with ratio thirty-two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset StatisticalMechanics
open Critical (mem_box_norm)
open Recovery.Block.Compact.Cut (thick mem_thick)

def zone (o : Site) (t : ℕ) : Finset Site := by
  classical
  exact (move o (box (24*t))).filter fun x => (8:ℝ)*t ≤ dist x o

def collar (o : Site) (t : ℕ) : Finset Site := thick (zone o t) (2*t)

def wall (o : Site) (r : ℕ) : Finset Site := by
  classical
  exact (move o (box r)).filter fun x => dist x o = r

def scale (t j : ℕ) : ℕ := t * 32^j

private theorem centered_distance (o x : Site) : dist (o + x) o = dist x 0 := by
  simpa only [add_zero] using dist_add_left o x 0

private theorem move_radius {o x : Site} {r : ℕ} :
    x ∈ move o (box r) ↔ dist x o ≤ r := by
  have ex : ∃ y : Site, x = o + y := ⟨x-o,by abel⟩
  obtain ⟨y,rfl⟩ := ex
  rw [mem_move,centered_distance,dist_zero_right,mem_box_norm]

theorem mem_zone {o x : Site} {t : ℕ} :
    x ∈ zone o t ↔ (8:ℝ)*t ≤ dist x o ∧ dist x o ≤ 24*t := by
  simp only [zone,mem_filter,move_radius,Nat.cast_mul,Nat.cast_ofNat,and_comm]

theorem mem_wall {o x : Site} {r : ℕ} : x ∈ wall o r ↔ dist x o = r := by
  simp only [wall,mem_filter,move_radius]
  exact ⟨And.right,fun h => ⟨h.le,h⟩⟩

theorem wall_subset_zone {o : Site} {r t : ℕ} (h₀ : 8*t ≤ r) (h₁ : r ≤ 24*t) :
    wall o r ⊆ zone o t := by
  intro x hx
  rw [mem_zone,mem_wall.mp hx]
  exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩

theorem zone_subset_collar (o : Site) (t : ℕ) : zone o t ⊆ collar o t := by
  intro x hx
  exact mem_thick.mpr ⟨x,hx,by simp⟩

theorem zone_nonempty (o : Site) (t : ℕ) : (zone o t).Nonempty := by
  let x : Site := Pi.single 0 (8*(t:ℤ))
  have h : dist (o+x) o = (8:ℝ)*t := by
    rw [centered_distance,dist_zero_right]
    norm_num [x,Pi.norm_single,Int.norm_eq_abs]
  refine ⟨o+x,mem_zone.mpr ⟨h.ge,?_⟩⟩
  rw [h]
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem collar_radius {o x : Site} {t : ℕ} (hx : x ∈ collar o t) :
    (6:ℝ)*t ≤ dist x o ∧ dist x o ≤ 26*t := by
  obtain ⟨y,hy,hxy⟩ := mem_thick.mp hx
  have h₀ := (mem_zone.mp hy).1
  have h₁ := (mem_zone.mp hy).2
  have hu := dist_triangle x y o
  have hl := dist_triangle y x o
  rw [dist_comm y x] at hl
  push_cast at hxy
  constructor <;> linarith only [hxy,h₀,h₁,hu,hl]

theorem scale_pos {t : ℕ} (ht : 1 ≤ t) (i : ℕ) : 1 ≤ scale t i := by
  unfold scale
  exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by decide : 0 < (32:ℕ)) _))

theorem scale_step (t : ℕ) {i j : ℕ} (hij : i < j) :
    32 * scale t i ≤ scale t j := by
  calc
    _ = t * 32^(i+1) := by simp only [scale,pow_succ]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide) hij)

theorem zone_gap (o : Site) (t : ℕ) {i j : ℕ} (hij : i ≠ j)
    {x y : Site} (hx : x ∈ zone o (scale t i)) (hy : y ∈ zone o (scale t j)) :
    4*(scale t i : ℝ) ≤ ‖x-y‖ := by
  have hx' := mem_zone.mp hx
  have hy' := mem_zone.mp hy
  have hs := dist_triangle x y o
  have hr := dist_triangle y x o
  rw [dist_comm y x] at hr
  rw [← dist_eq_norm]
  rcases lt_or_gt_of_ne hij with hij | hij
  · have h : 32*(scale t i : ℝ) ≤ scale t j := by exact_mod_cast scale_step t hij
    linarith only [h,hx'.2,hy'.1,hr,Nat.cast_nonneg (α := ℝ) (scale t i)]
  · have h : 32*(scale t j : ℝ) ≤ scale t i := by exact_mod_cast scale_step t hij
    linarith only [h,hx'.1,hy'.2,hs,Nat.cast_nonneg (α := ℝ) (scale t j)]

theorem collar_disjoint (o : Site) {t : ℕ} (ht : 1 ≤ t) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (collar o (scale t i)) (collar o (scale t j)) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  have hx := collar_radius hi
  have hy := collar_radius hj
  have hip : (1:ℝ) ≤ scale t i := by exact_mod_cast scale_pos ht i
  have hjp : (1:ℝ) ≤ scale t j := by exact_mod_cast scale_pos ht j
  rcases lt_or_gt_of_ne hij with hij | hij
  · have h : 32*(scale t i : ℝ) ≤ scale t j := by exact_mod_cast scale_step t hij
    linarith only [h,hx.2,hy.1,hip]
  · have h : 32*(scale t j : ℝ) ≤ scale t i := by exact_mod_cast scale_step t hij
    linarith only [h,hx.1,hy.2,hjp]

theorem zone_origin (t : ℕ) : zone 0 t ⊆ box (24*t) := by
  intro x hx
  exact mem_box_norm.mpr (by
    simpa only [dist_zero_right,Nat.cast_mul,Nat.cast_ofNat] using (mem_zone.mp hx).2)

theorem zone_move (o : Site) (t : ℕ) : zone o t = move o (zone 0 t) := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : Site, x = o+y := ⟨x-o,by abel⟩
  rw [mem_move,mem_zone,mem_zone,centered_distance]

theorem collar_move (o : Site) (t : ℕ) : collar o t = move o (collar 0 t) := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : Site, x = o+y := ⟨x-o,by abel⟩
  rw [mem_move,collar,collar,mem_thick,mem_thick,zone_move]
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨a,rfl⟩ : ∃ a : Site, z = o+a := ⟨z-o,by abel⟩
    exact ⟨a,(mem_move o a).mp hz,by simpa only [dist_add_left] using hd⟩
  · rintro ⟨a,ha,hd⟩
    exact ⟨o+a,(mem_move o a).mpr ha,by simpa only [dist_add_left] using hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
