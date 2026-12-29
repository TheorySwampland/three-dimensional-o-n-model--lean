module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reciprocal mesh gives a lattice radius for the fixed test
window and a disjoint lattice box inside the far exterior threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Critical Filter Set StatisticalMechanics
open Scaling.Equator.Arm.Opening.Guard (mem_cube)
open Scaling.Equator.Prior.Square (coordinate_norm)

def radius (a : ℕ → Spacing) (i : ℕ) : ℕ := ⌊(a i).val⁻¹⌋₊

theorem radius_tendsto {a : ℕ → Spacing} (ha : Vanishing a) :
    Tendsto (radius a) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  have hpos : 0 < (n:ℝ)+1 := by positivity
  filter_upwards [ha.eventually_lt_const (inv_pos.mpr hpos)] with i hi
  have h := (lt_inv_comm₀ (a i).property hpos).mp hi
  exact Nat.le_floor (by linarith only [h])

theorem window_bound {a : ℕ → Spacing} (ha : Vanishing a) (u v : ℂ) (n : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ i in atTop,
      (finite_window (a i) u v n).toFinset ⊆ move 0 (box (N * radius a i)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := lower u n) (b := upper v n)).isBounded.exists_norm_le
  obtain ⟨K,hK⟩ := exists_nat_ge C
  refine ⟨2*(K+1), Nat.mul_pos (by decide) (Nat.succ_pos _), ?_⟩
  filter_upwards [(radius_tendsto ha).eventually_ge_atTop 1] with i hi
  intro x hx
  have hx' := (Set.Finite.mem_toFinset _).mp hx
  have hxI : location (a i) x ∈ Icc (lower u n) (upper v n) :=
    ⟨fun j => (hx' j).1.le, fun j => (hx' j).2.le⟩
  have hi' : (1:ℝ) ≤ radius a i := by exact_mod_cast hi
  have hR : (a i).val⁻¹ ≤ 2*(radius a i : ℝ) := by
    have h : (a i).val⁻¹ < (radius a i : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hi']
  refine mem_cube.mpr ?_
  rw [sub_zero]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
  rw [Int.norm_eq_abs]
  have hj := (norm_le_pi_norm (location (a i) x) j).trans (hC _ hxI)
  change ‖(a i).val * (x j : ℝ)‖ ≤ C at hj
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a i).property] at hj
  calc
    _ ≤ ((K:ℝ)+1)*(a i).val⁻¹ := by
      rw [← div_eq_mul_inv]
      refine (le_div_iff₀ (a i).property).mpr ?_
      rw [mul_comm]
      linarith only [hj,hK]
    _ ≤ ((K:ℝ)+1)*(2*(radius a i : ℝ)) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring

theorem exterior_disjoint (a : Spacing) (m : ℕ) {M : ℝ} (hM : (m:ℝ)+1 ≤ M) :
    Disjoint (exterior a M) (move 0 (box (m * ⌊a.val⁻¹⌋₊)) : Set Site) := by
  refine Set.disjoint_left.mpr fun x hx hbox => ?_
  have hbox' : ‖x‖ ≤ (m:ℝ)*(⌊a.val⁻¹⌋₊:ℕ) := by
    have h := mem_cube.mp hbox
    simpa only [sub_zero, Nat.cast_mul] using h
  have hfloor : a.val * (⌊a.val⁻¹⌋₊ : ℕ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr a.property.le)) a.property.le
    rwa [mul_inv_cancel₀ a.property.ne'] at h
  have hm : (m:ℝ) ≤ M-1 := by linarith only [hM]
  have hc (j : Fin 3) : |location a x j| ≤ M-1 := by
    change |a.val * (x j : ℝ)| ≤ M-1
    rw [abs_mul, abs_of_pos a.property]
    calc
      _ ≤ a.val*((m:ℝ)*(⌊a.val⁻¹⌋₊:ℕ)) :=
        mul_le_mul_of_nonneg_left ((coordinate_norm x j).trans hbox') a.property.le
      _ = (m:ℝ)*(a.val*(⌊a.val⁻¹⌋₊:ℕ)) := by ring
      _ ≤ (m:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hfloor
      _ ≤ _ := hm
  exact (Seam.Geometry.mem_plane_image.mp hx).2 ⟨abs_le.mp (hc 1),abs_le.mp (hc 2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
