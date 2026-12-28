module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Local

/-!
# Discrete differences of the axial current window
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {r : ℕ} {n : ℤ}

theorem p_inside (hr : 0 < r) (hn : 0 ≤ n) (hn' : n ≤ (r:ℤ)) :
    p r n = ((n:ℝ) / r)^2 * (3 - 2 * ((n:ℝ) / r)) := by
  rcases hn.eq_or_lt with h | h
  · subst n
    simp [p]
  rcases hn'.eq_or_lt with h' | h'
  · subst n
    simp [p_one hr, (Nat.cast_pos (α := ℝ)).mpr hr |>.ne']
    norm_num
  · rw [p, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h')]

private theorem cubic {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ y^2 * (3 - 2*y) - x^2 * (3 - 2*x) ∧
    y^2 * (3 - 2*y) - x^2 * (3 - 2*x) ≤ 6 * (y-x) := by
  have hp : 0 ≤ y := hx.trans hxy
  have hu : x ≤ 1 := hxy.trans hy
  rw [show y^2 * (3 - 2*y) - x^2 * (3 - 2*x) =
    (3*(x+y) - 2*(x^2+x*y+y^2)) * (y-x) by ring]
  refine ⟨mul_nonneg ?_ (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)⟩
  · nlinarith only [sq_nonneg (x-y), mul_nonneg hx (sub_nonneg.mpr hu),
      mul_nonneg hp (sub_nonneg.mpr hy)]
  · linarith only [hu, hy, sq_nonneg x, sq_nonneg y, mul_nonneg hx hp]

theorem delta (hr : 0 < r) (n : ℤ) :
    0 ≤ p r (n+1) - p r n ∧ p r (n+1) - p r n ≤ 6/(r:ℝ) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [p_zero _ (by omega : n+1 ≤ 0), p_zero _ hn.le, sub_self]
    exact ⟨le_rfl, by positivity⟩
  rcases le_or_gt (r:ℤ) n with hu | hu
  · rw [p_one hr (by omega : (r:ℤ) ≤ n+1), p_one hr hu, sub_self]
    exact ⟨le_rfl, by positivity⟩
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  rw [p_inside hr (by omega : 0 ≤ n+1) (by omega), p_inside hr hn hu.le]
  have hc := cubic (div_nonneg (by exact_mod_cast hn : (0:ℝ) ≤ n) hp.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast (show n ≤ n+1 by omega) :
      (n:ℝ) ≤ ((n+1:ℤ):ℝ)) hp.le)
    ((div_le_one hp).mpr (by exact_mod_cast (show n+1 ≤ (r:ℤ) by omega)))
  exact ⟨hc.1, hc.2.trans_eq (by push_cast; ring)⟩

theorem b_bound (r : ℕ) (n : ℤ) : |b r n| ≤ 1 := by
  have h₁ := p_bounds r n
  have h₂ := p_bounds r (n-(r:ℤ))
  rw [b, abs_le]
  constructor <;> linarith

theorem coeff_bound (hr : 0 < r) (i : Fin 3) (x : Site) : |coeff r i x| ≤ 6/(r:ℝ) := by
  rw [coeff, abs_mul, Finset.abs_prod, abs_of_nonneg (delta hr _).1]
  exact (mul_le_of_le_one_right (delta hr _).1
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => b_bound _ _))).trans (delta hr _).2


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
