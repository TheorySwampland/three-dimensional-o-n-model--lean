module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Ends
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate

/-! The partition function of a layered graph between two ends at a small
imaginary angle. The angle is distributed evenly over the edges, so the
contact cost is of the order of the area divided by the number of layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LeeYang

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {ℓ : I → ℕ} {n : ℕ} {β A h : ℝ}


/-- The contact cost of the linear angle. -/
theorem end_cost (hL : Layered u v J ℓ n β A) (hn : 1 ≤ n) (y : ℝ) :
    gaugeCost u v J Prod.snd (endStrength ℓ n β h) (endAngle ℓ n) (fun x => (ℓ x : ℝ)) y ≤
      ((n:ℝ) + 1) * (β * A) * (Real.cosh y - 1) := by
  let c := Real.cosh y - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_cosh y)
  have h1 : ∑ e, J e * (Real.cosh (y * ((ℓ (v e) : ℝ) - ℓ (u e))) - 1) ≤
      ((n - 1 : ℕ) : ℝ) * (β * A) * c := by
    refine le_trans (Finset.sum_le_sum fun e _ => ?_)
      ((Finset.sum_mul _ _ c).symm.trans_le (mul_le_mul_of_nonneg_right (hL.crossing_total n) hc))
    have h2 := hL.step e
    have h3 := hL.range (u e)
    have h4 := hL.range (v e)
    by_cases h5 : ℓ (u e) = ℓ (v e)
    · simp [h5]
    · rw [ite_eq_right h5, ite_eq_left (by omega)]
      refine le_of_eq (congrArg _ ?_)
      rcases (show ℓ (v e) = ℓ (u e) + 1 ∨ ℓ (u e) = ℓ (v e) + 1 by omega) with h6 | h6
      · rw [h6]
        push_cast
        rw [add_sub_cancel_left, mul_one]
      · rw [h6]
        push_cast
        rw [show y * ((ℓ (v e) : ℝ) - ((ℓ (v e) : ℝ) + 1)) = -y by ring, Real.cosh_neg]
  have h7 : ∑ k, endStrength ℓ n β h k * (Real.cosh (y * (endAngle ℓ n k - ℓ k.2)) - 1) ≤
      2 * (β * A) * c := by
    rw [sum_ends]
    have h8 (x : I) : edgeField ℓ β x * (Real.cosh (y * (0 - ℓ x)) - 1) = edgeField ℓ β x * c := by
      by_cases hx : ℓ x = 1
      · rw [hx, Nat.cast_one, zero_sub, mul_neg, mul_one, Real.cosh_neg]
      · simp [edgeField, hx]
    have h9 (x : I) : edgeField (fun x => n + 1 - ℓ x) β x * (Real.cosh (y * ((n:ℝ) + 1 - ℓ x)) - 1) =
        edgeField (fun x => n + 1 - ℓ x) β x * c := by
      by_cases hx : n + 1 - ℓ x = 1
      · have h10 : ℓ x = n := by
          have := hL.range x
          omega
        rw [h10, add_sub_cancel_left, mul_one]
      · simp [edgeField, hx]
    have h10 : ∑ x, (endStrength ℓ n β h (0,x) * (Real.cosh (y * (endAngle ℓ n (0,x) - ℓ x)) - 1) +
        (endStrength ℓ n β h (1,x) * (Real.cosh (y * (endAngle ℓ n (1,x) - ℓ x)) - 1) +
          endStrength ℓ n β h (2,x) * (Real.cosh (y * (endAngle ℓ n (2,x) - ℓ x)) - 1))) =
            (∑ x, edgeField ℓ β x + ∑ x, edgeField (fun x => n + 1 - ℓ x) β x) * c := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [endStrength, endAngle, ite_true, one_ne_zero, ite_false,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, h8, h9, sub_self, mul_zero,
        Real.cosh_zero, zero_add]
      ring
    refine h10.trans_le (mul_le_mul_of_nonneg_right ?_ hc)
    linarith only [sum_edgeField hL, sum_edgeField hL.reverse]
  have h11 : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [gaugeCost]
  refine (add_le_add h1 h7).trans_eq ?_
  rw [h11]
  ring

/-- The partition function at a small imaginary angle. -/
theorem end_value_le [DecidableEq I] (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j)
    (hL : Layered u v J ℓ n β A) (hβ : 0 < β) (hA : 0 < A) (hn : 1 ≤ n) (hh : 0 < h) (hh1 : h ≤ 1)
    {t : ℝ} (ht : |t| * ((n:ℝ) + 1) < 1/2) :
    ‖legValue (N := N) i j u v J Prod.snd (endStrength ℓ n β h) (endAngle ℓ n) (t * Complex.I)‖ ≤
      Real.exp (t^2 / 2 * (h^2 / 2 * ∑ x, ∑ y, ((ℓ x : ℝ) - ℓ y)^2 *
          kernel i j u v J (endField ℓ n β h) x y + 2 * (momentBound β * A / h)) +
        64 * (β * A) * t^4 * ((n:ℝ) + 1)^3) *
      ‖legValue (N := N) i j u v J Prod.snd (endStrength ℓ n β h) (endAngle ℓ n) 0‖ := by
  let m : ℝ := (n:ℝ) + 1
  have hm : 0 < m := by positivity
  have hm1 : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hbA : 0 < β * A := mul_pos hβ hA
  have hle := legValue_imaginary_le (N := N) (i := i) (j := j) (u := u) (v := v) (κ := Prod.snd)
    (g := endStrength ℓ n β h) (d := endAngle ℓ n) (D := m) (R := 1 / m) (C := β * A / m) (t := t)
    hij hL.coupling (endStrength_nonneg hβ.le hh.le)
    (fun x => ⟨(1,x), rfl, by simpa [endStrength] using hh⟩) (by positivity) (by positivity)
    (fun k => by
      have h5 : (ℓ k.2 : ℝ) ≤ n := Nat.cast_le.mpr (hL.range k.2).2
      unfold endAngle
      split_ifs
      · rw [abs_zero]
        exact hm.le
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact h5.trans (le_add_of_nonneg_right zero_le_one)
      · rw [abs_of_pos hm])
    (by
      rw [one_div, inv_mul_cancel₀ hm.ne']
      linarith only [Real.pi_gt_three])
    (fun x => (ℓ x : ℝ)) (fun y hy => by
      refine (end_cost hL hn y).trans ?_
      have h5 : Real.cosh y - 1 ≤ (1 / m)^2 := by
        rw [← Real.cosh_abs]
        refine (FixedCenter.Large.Charge.cosh_sub_one_le (abs_nonneg y)
          (hy.trans ((div_le_one hm).mpr hm1))).trans ?_
        exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      change m * (β * A) * (1 / m)^2 = _
      field_simp)
    (by
      rw [div_div, lt_div_iff₀ (by positivity)]
      change |t| * m < 1/2 at ht
      linarith only [ht])
  refine hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  rw [legTotal_ends]
  refine add_le_add (mul_le_mul_of_nonneg_left (end_curvature h2 h4 hij hL hh hh1) (by positivity))
    (le_of_eq ?_)
  have h6 : |t|^4 = t^4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  change 64 * (β * A / m) * (|t| / (1 / m))^4 = 64 * (β * A) * t^4 * m^3
  rw [div_div_eq_mul_div, div_one, mul_pow, h6]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
