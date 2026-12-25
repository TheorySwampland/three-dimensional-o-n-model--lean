module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label

/-! Arithmetic of the integer supremum norm on the lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)

theorem radius_cast (x : Site) : (radius x : ℝ) = ‖x‖ := by
  simpa only [sub_zero,dist_zero_right] using radius_sub x 0

theorem radius_neg (x : Site) : radius (-x) = radius x := by
  have h : (radius (-x) : ℝ) = radius x := by rw [radius_cast,radius_cast,norm_neg]
  exact_mod_cast h

theorem radius_comm (x y : Site) : radius (x - y) = radius (y - x) := by
  rw [← radius_neg,neg_sub]

theorem radius_add (x y : Site) : radius (x + y) ≤ radius x + radius y := by
  have h : (radius (x + y) : ℝ) ≤ radius x + radius y := by
    simpa only [radius_cast] using norm_add_le x y
  exact_mod_cast h

theorem radius_triangle (x y z : Site) : radius (x - z) ≤ radius (x - y) + radius (y - z) := by
  simpa using radius_add (x - y) (y - z)

@[simp] theorem radius_zero : radius 0 = 0 := by simp [radius]

theorem radius_eq_zero {x : Site} : radius x = 0 ↔ x = 0 := by
  rw [← Nat.cast_eq_zero (R := ℝ),radius_cast,norm_eq_zero]

@[simp] theorem radius_axis (r : ℕ) : radius (axis r) = r := by
  have h : (radius (axis r) : ℝ) = r := by
    rw [radius_cast,axis,Pi.norm_single,Int.norm_natCast]
  exact_mod_cast h

theorem coord_le (x : Site) (k : Fin 3) : (x k).natAbs ≤ radius x := by
  have h : ((x k).natAbs : ℝ) ≤ radius x := by
    rw [radius_cast,← Int.norm_natCast,Int.natCast_natAbs]
    simpa [Int.norm_eq_abs] using norm_le_pi_norm x k
  exact_mod_cast h

theorem radius_le_iff {x : Site} {n : ℕ} : radius x ≤ n ↔ ∀ k, (x k).natAbs ≤ n := by
  refine ⟨fun h k => (coord_le x k).trans h,fun h => ?_⟩
  have hh : (radius x : ℝ) ≤ n := by
    rw [radius_cast]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs]
    exact_mod_cast h k
  exact_mod_cast hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
