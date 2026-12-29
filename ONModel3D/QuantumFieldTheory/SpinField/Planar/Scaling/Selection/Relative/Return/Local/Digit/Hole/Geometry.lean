module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Schedule

/-! A double zero places the site deep inside a tile whose entire
ancestor has digit zero. The clearance remains a fixed proportion of
the terminal width when the two zeroes lie in the prescribed suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band (Tree)

def clearance (m L s : ℕ) : ℝ := (width m:ℝ)^s/(4*(width m:ℝ)^L)

theorem clearance_pos (m L s : ℕ) : 0 < clearance m L s := by
  unfold clearance
  have h : (0:ℝ) < width m := by exact_mod_cast Block.width_pos m
  positivity

theorem doubleZero_tile {m t : ℕ} {x y : Site} (hx : doubleZero m t x)
    (hy : ‖y-x‖ ≤ ((width m)^t*m:ℕ)) : digit m (t+1) y = 0 := by
  let a := ancestor m (t+1) x
  let z := (width m)^(t+1) • a
  have hr : residue m (t+1) x = residue m t x := by
    rw [residue_succ,hx.1,smul_zero,add_zero]
  have hcenter : ‖x-z‖ ≤ (radius m t:ℝ) := by
    change ‖residue m (t+1) x‖ ≤ _
    rw [hr]
    exact mem_box_norm.mp (residue_mem m t x)
  have hsize : ‖y-z‖ ≤ (radius m (t+1):ℝ) := by
    have he := (norm_sub_le_norm_sub_add_norm_sub y x z).trans (add_le_add hy hcenter)
    simpa only [radius,Nat.cast_add,add_comm] using he
  have ha : ancestor m (t+1) y = a := by
    rw [ancestor_index]
    apply Block.mem_tile.mp
    rw [Block.tile,Block.center,zero_add,Block.mem_move_box,width_radius]
    exact hsize
  change (Tree.offset m (ancestor m (t+1) y)).val = 0
  rw [ha]
  exact hx.2

theorem suffix_clearance {m L s : ℕ} (hm : 1 ≤ m) {x : Site}
    (hx : ∃ t, s-L ≤ t ∧ t+1 < s ∧ doubleZero m t x) :
    ∃ t < s, ∀ y : Site, ‖y-x‖ ≤ clearance m L s → digit m t y = 0 := by
  obtain ⟨t,ht,hs,hzero⟩ := hx
  refine ⟨t+1,hs,fun y hy => doubleZero_tile hzero (hy.trans ?_)⟩
  have hw : (1:ℝ) ≤ width m := by exact_mod_cast Block.width_pos m
  have hp : (width m:ℝ)^s ≤ (width m:ℝ)^(t+L) := pow_le_pow_right₀ hw (by omega)
  have hmul : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (width m:ℝ)^L := pow_pos (zero_lt_one.trans_le hw) _
  unfold clearance
  push_cast
  apply (div_le_iff₀ (mul_pos (by norm_num) hn)).mpr
  rw [pow_add] at hp
  refine hp.trans ?_
  calc
    _ ≤ ((width m:ℝ)^t * m) * (width m:ℝ)^L :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hmul) hn.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn.le (by norm_num)) (by positivity)

theorem common_segment {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {q : ℕ} (x : Fin q → Site) :
    ∃ a ∈ box (radius m k), ∀ (i : Fin q) (start s : ℕ), start+s ≤ k → 2*q+2 ≤ s →
      let z := residue m s (ancestor m start (x i+a))
      z ∈ box (radius m s) ∧
        ∃ t < s, ∀ y : Site, ‖y-z‖ ≤ clearance m (2*q+2) s → digit m t y = 0 := by
  obtain ⟨a,ha,h⟩ := common_translation m k x
  refine ⟨a,ha,fun i start s hs hL => ?_⟩
  refine ⟨residue_mem ..,suffix_clearance hm ?_⟩
  obtain ⟨t,ht,ht',hz⟩ := h i (start+(s-(2*q+2))) (2*q+2) (by omega) le_rfl
  let l := t-start
  have hl : t = l+start := by dsimp [l]; omega
  have hl' : t+1 = (l+1)+start := by omega
  refine ⟨l,by dsimp [l]; omega,by omega,?_⟩
  constructor
  · rw [residue_digit (show l < s by omega),← digit_at_ancestor,← hl]
    exact hz.1
  · rw [residue_digit (show l+1 < s by omega),← digit_at_ancestor,← hl']
    exact hz.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
