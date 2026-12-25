module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition

/-! The supremum radius of a lattice site, its comparison with the
Euclidean square and its change under one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Infrared (step)

variable {x y : Site} {k : Fin 3} {r : ℕ}

theorem natAbs_le_rad (x : Site) (k : Fin 3) : (x k).natAbs ≤ rad x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)

theorem abs_le_rad (x : Site) (k : Fin 3) : |(x k : ℝ)| ≤ rad x := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast natAbs_le_rad x k

theorem rad_le_iff : rad x ≤ r ↔ ∀ k, (x k).natAbs ≤ r := by
  simp [rad]

theorem mem_box_iff : x ∈ box r ↔ rad x ≤ r := by
  rw [rad_le_iff, box, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc]
  omega

theorem exists_rad (x : Site) : ∃ k, (x k).natAbs = rad x := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0,Finset.mem_univ _⟩
    fun k => (x k).natAbs
  exact ⟨k,hk.symm⟩

theorem square_nonneg (x : Site) : 0 ≤ square x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq_le_square (x : Site) (k : Fin 3) : (x k : ℝ)^2 ≤ square x :=
  Finset.single_le_sum (f := fun k => (x k : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

theorem rad_sq_le_square (x : Site) : (rad x : ℝ)^2 ≤ square x := by
  obtain ⟨k,hk⟩ := exists_rad x
  refine le_trans (le_of_eq ?_) (coord_sq_le_square x k)
  rw [← hk, ← sq_abs ((x k : ℤ) : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem square_le (x : Site) : square x ≤ 3 * (rad x : ℝ)^2 := by
  have h (k : Fin 3) : (x k : ℝ)^2 ≤ (rad x : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_rad x k) 2
  rw [square, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

@[simp] theorem rad_neg (x : Site) : rad (-x) = rad x := by
  simp [rad]

@[simp] theorem rad_zero : rad 0 = 0 := by simp [rad]

theorem rad_eq_zero : rad x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => by rw [h, rad_zero]⟩
  exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h ▸ natAbs_le_rad x k))

@[simp] theorem square_neg (x : Site) : square (-x) = square x := by
  simp [square]

@[simp] theorem square_zero : square 0 = 0 := by simp [square]

theorem step_apply (k m : Fin 3) : step k m = if m = k then 1 else 0 := by
  simp only [step, Pi.single_apply]

theorem rad_add_le (x y : Site) : rad (x + y) ≤ rad x + rad y :=
  rad_le_iff.mpr fun k => (Int.natAbs_add_le _ _).trans
    (add_le_add (natAbs_le_rad x k) (natAbs_le_rad y k))

theorem rad_step (k : Fin 3) : rad (step k) = 1 := by
  refine le_antisymm (rad_le_iff.mpr fun m => ?_) ?_
  · rw [step_apply]
    split_ifs <;> simp
  · simpa [step_apply] using natAbs_le_rad (step k) k

theorem rad_add_step_le (x : Site) (k : Fin 3) : rad (x + step k) ≤ rad x + 1 :=
  (rad_add_le _ _).trans_eq (by rw [rad_step])

theorem rad_sub_step_le (x : Site) (k : Fin 3) : rad (x - step k) ≤ rad x + 1 := by
  rw [sub_eq_add_neg]
  exact (rad_add_le _ _).trans_eq (by rw [rad_neg, rad_step])

theorem rad_le_add_step (x : Site) (k : Fin 3) : rad x ≤ rad (x + step k) + 1 := by
  simpa using rad_sub_step_le (x + step k) k

theorem rad_le_sub_step (x : Site) (k : Fin 3) : rad x ≤ rad (x - step k) + 1 := by
  simpa using rad_add_step_le (x - step k) k

theorem square_add_step (x : Site) (k : Fin 3) :
    square (x + step k) = square x + 2 * x k + 1 := by
  fin_cases k <;> simp [square, Fin.sum_univ_three, step_apply] <;> ring

theorem square_sub_step (x : Site) (k : Fin 3) :
    square (x - step k) = square x - 2 * x k + 1 := by
  fin_cases k <;> simp [square, Fin.sum_univ_three, step_apply] <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
