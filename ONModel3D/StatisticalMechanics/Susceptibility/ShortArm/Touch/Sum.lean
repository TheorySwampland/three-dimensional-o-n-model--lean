module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
public import ONModel3D.StatisticalMechanics.Directional.Neighbor
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Exit
import Mathlib.Tactic

/-! Charge the crossing edges to their exterior endpoints. Only vertices
in the next shell can contribute, and each has at most six neighbours. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch

open Directional (adjacent adjacent_symm card_adjacent mem_adjacent)
open PhaseDiagram.Decay.Radial (rad mem_box_iff rad_add_step_le rad_sub_step_le)
open ShortArm.Flag (Bond hit)

variable {R r : ℕ} {D : Finset Bond}

private theorem next {x y : Site} (hx : x ∈ box r) (hy : y ∉ box r) (he : x ∈ adjacent y) :
    y ∈ Wire.wall (r+1) := by
  rw [mem_box_iff] at hx hy
  have hu : rad y ≤ rad x + 1 := by
    obtain ⟨i,rfl|rfl⟩ := mem_adjacent.mp (adjacent_symm he)
    · exact rad_add_step_le x i
    exact rad_sub_step_le x i
  exact Flag.mem_wall.mpr (by omega)

private theorem reverse_sum (A B : Finset Site) (f : Site → Site → ℝ) :
    (∑ x ∈ A, ∑ y ∈ adjacent x ∩ B, f x y) =
    ∑ y ∈ B, ∑ x ∈ adjacent y ∩ A, f x y := by
  have h (u : Site) (V : Finset Site) :
      adjacent u ∩ V = V.filter (fun v => v ∈ adjacent u) := by
    ext v
    rw [Finset.mem_inter,Finset.mem_filter,and_comm]
  simp only [h,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    if_congr ⟨adjacent_symm,adjacent_symm⟩ rfl rfl

theorem sum_le (f : Site → Site → ℝ) (hb : ∀ x y, |f x y| ≤ 2)
    (hz : ∀ x ∈ box r, ∀ y ∈ box R, ¬ hit D y (Wire.wall R) → f x y = 0) :
    |∑ x ∈ box r, ∑ y ∈ adjacent x ∩ (box R \ box r), f x y| ≤
      12 * (Cut.contacts R r D : ℝ) := by
  classical
  let A := (Wire.wall (r+1)).filter fun y => hit D y (Wire.wall R)
  let B := box R \ box r
  let g (y : Site) := ∑ x ∈ adjacent y ∩ box r, f x y
  have hzero (y) (hy : y ∈ B) (hn : y ∉ B ∩ A) : g y = 0 := by
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_sdiff.mp hy
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hxy,hx⟩ := Finset.mem_inter.mp hx
    exact hz _ hx _ hy₁ fun h =>
      hn (Finset.mem_inter.mpr ⟨hy,Finset.mem_filter.mpr ⟨next hx hy₂ hxy,h⟩⟩)
  have hg (y) : |g y| ≤ 12 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => hb x y).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : (((adjacent y ∩ box r).card : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (card_adjacent y)
    linarith only [hc]
  rw [reverse_sum]
  change |∑ y ∈ B, g y| ≤ 12 * (A.card : ℝ)
  rw [← Finset.sum_subset Finset.inter_subset_left hzero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun y _ => hg y).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Finset.card_le_card Finset.inter_subset_right)) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch
