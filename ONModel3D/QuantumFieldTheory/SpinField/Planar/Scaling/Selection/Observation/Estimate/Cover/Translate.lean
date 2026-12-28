module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Relative
import Mathlib.Tactic.Linarith

/-! Translate the velocity while leaving the radial coordinate fixed.
In the far field the velocity itself is bounded in the annulus units,
uniformly over all translations used in the three box averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

variable {n m H R M : ℕ} {a : Spacing} {d : ℤ} {z w : Site} {X B : ℝ}
    {x : Fin n → Site} {i : Fin n} {j : Fin 3} {v : Fin 3 → Site → ℝ}

theorem translate_bound (hz : z ∈ offsets a m M d) (hx : a.val * ‖x i‖ ≤ X)
    (hv : |v j (x i + z + w)| ≤ B) :
    |a.val * ((x i + z) j:ℝ) - v j (x i + z + w)| ≤ radius a d + X + B := by
  have h := radial_zero a j (x i + z)
  rw [radial,sub_zero] at h
  refine (abs_sub _ _).trans (add_le_add (h.trans ?_) hv)
  have hr : a.val * ‖z‖ ≤ radius a d := (offset_bounds hz).1.trans (le_max_right a.val (Real.exp d))
  linarith only [hr,hx,mul_le_mul_of_nonneg_left (norm_add_le (x i) z) a.property.le]

theorem translate_inner (hz : z ∈ offsets a m M d)
    (hv : v j (x i + z + w) = a.val * (x i j : ℝ)) :
    |a.val * ((x i + z) j:ℝ) - v j (x i + z + w)| ≤ radius a d := by
  have h := radial_zero a j z
  rw [radial,sub_zero] at h
  rw [hv,Pi.add_apply,Int.cast_add,mul_add,add_sub_cancel_left]
  exact h.trans ((offset_bounds hz).1.trans (le_max_right ..))

theorem translate_radial (a : Spacing) (v : Fin 3 → Site → ℝ)
    (y w : Site) (j : Fin 3) :
    |a.val * (y j:ℝ) - v j (y + w)| ≤ a.val * ‖w‖ + |radial a v j (y+w)| := by
  refine (abs_sub_le _ (a.val * ((y+w) j:ℝ)) _).trans (add_le_add ?_ le_rfl)
  rw [Pi.add_apply,Int.cast_add,mul_add,sub_add_cancel_left,abs_neg]
  simpa only [radial,sub_zero] using radial_zero a j w

theorem word_shift_far (H : ℕ) (hx : ∀ i, a.val * ‖x i‖ ≤ X/4)
    (hz : z ∈ offsets a m M d) (hX : X ≤ radius a d) (i : Fin n) (j : Fin 3) (w : Site) :
    |a.val * ((x i + z) j:ℝ) - Ward.flow a H x j (x i + z + w)| ≤
      (4096+12*(n:ℝ)) * radius a d := by
  have hr : 0 < radius a d := lt_of_lt_of_le a.property (le_max_left ..)
  refine (translate_bound hz (hx i) (flow_bound a H j _ hx)).trans ?_
  linarith only [hX,hr,mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]

theorem pair_shift_far {x : Fin 2 → Site} (R H : ℕ) (hx : ∀ i, a.val * ‖x i‖ ≤ X/4)
    (hz : z ∈ offsets a m M d) (hX : X ≤ radius a d) (i : Fin 2) (j : Fin 3) (w : Site) :
    |a.val * ((x i + z) j:ℝ) - pairFlow a R H x j (x i + z + w)| ≤
      (4096+12*(2:ℝ)) * radius a d := by
  have hr : 0 < radius a d := lt_of_lt_of_le a.property (le_max_left ..)
  refine (translate_bound hz (hx i) (pair_flow_bound a R H j _ hx)).trans ?_
  linarith only [hX,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
