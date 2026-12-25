module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess

/-! The increments `Z i` of the truncated second moment are controlled by the
energy of the same shell, arrival/radial.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

variable {G : Site → ℝ}

theorem cutoff_one {R : ℝ} (hR : 0 < R) {x : Site} (hx : square x ≤ R^2) : cutoff R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := (div_le_one (pow_pos hR 2)).mpr hx
  linarith

theorem cutoff_zero {R : ℝ} (hR : 0 < R) {x : Site} (hx : 4 * R^2 ≤ square x) :
    cutoff R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := (le_div_iff₀ (pow_pos hR 2)).mpr hx
  linarith

theorem cutoff_nonneg (R : ℝ) (x : Site) : 0 ≤ cutoff R x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (R : ℝ) (x : Site) : cutoff R x ≤ 1 := Real.smoothTransition.le_one _

theorem sq_rad_le {r : ℕ} {x : Site} (hx : r ≤ rad x) : (r:ℝ)^2 ≤ square x :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) 2).trans (rad_sq_le_square x)

/-- The test function of one increment. -/
def annulus (R : ℝ) (x : Site) : ℝ := square x * (cutoff (2*R) x - cutoff R x)

theorem annulus_inner {R : ℝ} (hR : 0 < R) {x : Site} (hx : 2 * (rad x : ℝ) ≤ R) : annulus R x = 0 := by
  have h1 : square x ≤ R^2 := by nlinarith [square_le x, Nat.cast_nonneg (α := ℝ) (rad x)]
  rw [annulus, cutoff_one hR h1, cutoff_one (by positivity) (h1.trans (by nlinarith)), sub_self,
    mul_zero]

theorem abs_annulus_le {R : ℝ} (hR : 0 < R) (x : Site) : |annulus R x| ≤ 16 * R^2 := by
  obtain hx | hx := le_total (4 * (2*R)^2) (square x)
  · rw [annulus, cutoff_zero (by positivity) hx, cutoff_zero hR (by nlinarith), sub_self, mul_zero,
      abs_zero]
    positivity
  · rw [annulus, abs_mul, abs_of_nonneg (square_nonneg x)]
    have h1 : |cutoff (2*R) x - cutoff R x| ≤ 1 := abs_le.mpr
      ⟨by linarith [cutoff_nonneg (2*R) x, cutoff_le_one R x],
        by linarith [cutoff_nonneg R x, cutoff_le_one (2*R) x]⟩
    exact (mul_le_of_le_one_right (square_nonneg x) h1).trans (hx.trans_eq (by ring))

theorem moment_increment (G : Site → ℝ) (j : ℕ) :
    moment G (j+1) - moment G j = ∑ x ∈ box (2^(j+2)), lap (lap G) x * annulus (2^j) x := by
  have hs : box (2^(j+1)) ⊆ box (2^(j+2)) := fun x hx => mem_box_iff.mpr
    ((mem_box_iff.mp hx).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have h1 : moment G j = ∑ x ∈ box (2^(j+2)), lap (lap G) x * (square x * cutoff (2^j) x) := by
    refine Finset.sum_subset hs fun x _ hx => ?_
    rw [mem_box_iff, not_le] at hx
    have h2 := sq_rad_le hx.le
    push_cast at h2
    rw [cutoff_zero (by positivity) (le_trans (le_of_eq (by ring)) h2), mul_zero, mul_zero]
  rw [h1, moment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [annulus, pow_succ']
  ring

theorem Kernel.moment_bound (h : Kernel G) :
    ∃ C, 0 ≤ C ∧ ∀ j, |moment G (j+1) - moment G j| ≤ C * excess G j := by
  refine ⟨11664 + ∑ j ∈ Finset.range 6, |moment G (j+1) - moment G j|, by positivity,
    fun j => ?_⟩
  have h0 : 0 ≤ ∑ j ∈ Finset.range 6, |moment G (j+1) - moment G j| := by positivity
  obtain hj | hj := lt_or_ge j 6
  · rw [excess_small hj, mul_one]
    have := Finset.single_le_sum (f := fun j => |moment G (j+1) - moment G j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h0)
      (h.excess_pos j).le)
    have hD := h.inserted_nonneg _ (three_le_pow hj)
    have hb (x : Site) : |lap (lap G) x * annulus (2^j) x| ≤
        lap (lap G) (axis (2^(j-3))) * (16 * (2^j)^2) := by
      obtain hx | hx := le_or_gt (2 * (rad x : ℝ)) (2^j)
      · rw [annulus_inner (by positivity) hx, mul_zero, abs_zero]
        positivity
      · have h1 : 2^(j-3) ≤ rad x := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
          rw [Nat.add_sub_cancel]
          have h2 : 2^(k+3) < 2 * rad x := by exact_mod_cast hx
          rw [pow_add] at h2
          omega
        have h3 := three_le_pow hj
        rw [abs_mul]
        exact mul_le_mul ((h.inserted_dominated x (h3.trans h1)).trans
          (h.inserted_axial _ _ h3 h1)) (abs_annulus_le (by positivity) x) (abs_nonneg _) hD
    rw [moment_increment]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun x _ => hb x).trans ?_)
    rw [nsmul_eq_mul, card_box]
    have hc : (2*((2^(j+2) : ℕ):ℝ)+1)^3 ≤ 729 * 8^j := by
      calc (2*((2^(j+2) : ℕ):ℝ)+1)^3 ≤ (9*2^j)^3 := by
            gcongr
            push_cast
            rw [pow_add]
            linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := j)]
        _ = 729 * 8^j := by
            rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]
            norm_num
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [excess_large hj, mul_add]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
    rw [show (32:ℝ) = 8 * 2 * 2 by norm_num, mul_pow, mul_pow]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
