module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Row
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.GCongr

/-! The Poincaré inequality on a cube of side n for every power at least one.
Two sites are joined by three coordinate lines, and the sums over both ends
are resampled one coordinate at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a x y : Site} {n : ℕ} {i : Fin 3} {S : LatticeBond → ℝ} {p : ℝ}

theorem row_rpow (hS : ∀ e, 0 ≤ S e) (hp : 1 ≤ p) (i : Fin 3) (x : Site) :
    row a n S i x ^ p ≤ (n:ℝ)^(p-1) * row a n (fun e => S e ^ p) i x := by
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hp fun t _ => ?_).trans_eq ?_
  · split
    · exact hS _
    · exact le_rfl
  · rw [Ico_card, row]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · rfl
    · exact Real.zero_rpow (by linarith)

/-- Two sites of a cube are joined by three coordinate lines. -/
theorem three_lines (hx : x ∈ cube a n) (hy : y ∈ cube a n) (u : Site → ℝ) :
    |u x - u y| ≤ row a n (slope u) 0 x + row a n (slope u) 1 (Function.update x 0 (y 0)) +
      row a n (slope u) 2 y := by
  have h₁ := update_mem hx (coord_mem hy 0)
  have h₂ := update_mem h₁ (coord_mem hy 1)
  have e₂ : Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2) = y := by
    ext i
    fin_cases i <;> simp [Function.update]
  have o₀ := oscillation hx (coord_mem hy 0) u
  have o₁ := oscillation h₁ (coord_mem hy 1) u
  have o₂ := oscillation h₂ (coord_mem hy 2) u
  rw [e₂] at o₂
  have hr : row a n (slope u) 2 (Function.update (Function.update x 0 (y 0)) 1 (y 1)) =
      row a n (slope u) 2 y := row_congr fun j hj => by
    fin_cases j
    · simp [Function.update]
    · simp
    · exact (hj rfl).elim
  rw [hr] at o₂
  have t₁ := abs_sub_le (u x) (u (Function.update x 0 (y 0))) (u y)
  have t₂ := abs_sub_le (u (Function.update x 0 (y 0)))
    (u (Function.update (Function.update x 0 (y 0)) 1 (y 1))) (u y)
  linarith

theorem poincare (hp : 1 ≤ p) (hn : 0 < n) (u : Site → ℝ) :
    ∑ x ∈ cube a n, |u x - mean (cube a n) u| ^ p ≤
      (3*n:ℝ)^p * ∑ e ∈ bondsIn (cube a n), slope u e ^ p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have hp₀ : 0 < p := by linarith
  let W (e : LatticeBond) : ℝ := slope u e ^ p
  have hW (e : LatticeBond) : 0 ≤ W e := Real.rpow_nonneg (slope_nonneg u e) p
  have h₁ {x : Site} (hx : x ∈ cube a n) : |u x - mean (cube a n) u| ^ p ≤
      ((n:ℝ)^3)⁻¹ * ∑ y ∈ cube a n, |u x - u y| ^ p := by
    have he : u x - mean (cube a n) u = ((n:ℝ)^3)⁻¹ * ∑ y ∈ cube a n, (u x - u y) := by
      rw [mean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, cube_card_real]
      field_simp
    rw [he, abs_mul, abs_of_pos (inv_pos.mpr hc), Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg _)]
    have hs : |∑ y ∈ cube a n, (u x - u y)| ^ p ≤
        ((n:ℝ)^3)^(p-1) * ∑ y ∈ cube a n, |u x - u y| ^ p := by
      refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp₀.le).trans ?_
      have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (cube a n) hp
        (fun y _ => abs_nonneg (u x - u y))
      rwa [cube_card_real] at this
    refine (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _)).trans_eq ?_
    rw [← mul_assoc, Real.inv_rpow hc.le, Real.rpow_sub_one hc.ne']
    have := (Real.rpow_pos_of_pos hc p).ne'
    field_simp
  have h₂ {x y : Site} (hx : x ∈ cube a n) (hy : y ∈ cube a n) : |u x - u y| ^ p ≤
      (3:ℝ)^(p-1) * (n:ℝ)^(p-1) * (row a n W 0 x + row a n W 1 (Function.update x 0 (y 0)) +
        row a n W 2 y) := by
    let f : Fin 3 → ℝ := ![row a n (slope u) 0 x, row a n (slope u) 1 (Function.update x 0 (y 0)),
      row a n (slope u) 2 y]
    have hf (i : Fin 3) : 0 ≤ f i := by fin_cases i <;> exact row_nonneg (slope_nonneg u) _ _
    have hs := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp fun i _ => hf i
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at hs
    refine (Real.rpow_le_rpow (abs_nonneg _) (three_lines hx hy u) hp₀.le).trans (hs.trans ?_)
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add (row_rpow (slope_nonneg u) hp _ _)
      (row_rpow (slope_nonneg u) hp _ _)) (row_rpow (slope_nonneg u) hp _ _)
  have h₃ : ∑ x ∈ cube a n, ∑ y ∈ cube a n, (row a n W 0 x +
      row a n W 1 (Function.update x 0 (y 0)) + row a n W 2 y) =
        (n:ℝ)^3 * (n * ∑ e ∈ bondsIn (cube a n), W e) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, cube_card_real]
    rw [sum_pair, ← Finset.mul_sum, ← sum_rows, Fin.sum_univ_three]
    ring
  calc _ ≤ ∑ x ∈ cube a n, ((n:ℝ)^3)⁻¹ * ∑ y ∈ cube a n, (3:ℝ)^(p-1) * (n:ℝ)^(p-1) *
        (row a n W 0 x + row a n W 1 (Function.update x 0 (y 0)) + row a n W 2 y) :=
        Finset.sum_le_sum fun x hx => (h₁ hx).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y hy => h₂ hx hy) (inv_nonneg.mpr hc.le))
    _ = (3:ℝ)^(p-1) * (n:ℝ)^p * ∑ e ∈ bondsIn (cube a n), W e := by
        rw [← Finset.mul_sum]
        simp only [← Finset.mul_sum]
        rw [h₃, Real.rpow_sub_one hn'.ne' p]
        field_simp
    _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hn'.le]
        have : (3:ℝ)^(p-1) ≤ 3^p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hE : 0 ≤ ∑ e ∈ bondsIn (cube a n), W e := Finset.sum_nonneg fun e _ => hW e
        gcongr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
