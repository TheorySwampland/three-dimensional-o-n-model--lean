module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Weight

/-! Dyadic bounds for the energy, the amplitude, the truncated moment and the
box sum of a kernel, arrival/radial.md (5) and the bound on `Z i` in (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

variable {G : Site → ℝ} {ρ : ℝ}

/-- The amplitude `a j`. -/
def scaled (G : Site → ℝ) (j : ℕ) : ℝ := 2^j * G (axis (2^j))

theorem rad_axis (t : ℕ) : rad (axis t) = t := by
  refine le_antisymm (rad_le_iff.mpr fun k => ?_) (by simpa [axis] using natAbs_le_rad (axis t) 0)
  by_cases hk : k = 0
  · simp [axis, hk]
  · simp [axis, hk]

theorem card_box (r : ℕ) : ((box r).card : ℝ) = (2*(r:ℝ)+1)^3 := by
  have h : (box r).card = (2*r+1)^3 := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  rw [h]
  push_cast
  ring

theorem excess_small {j : ℕ} (hj : j < 6) : excess G j = 1 := by simp [excess, hj]

theorem excess_large {j : ℕ} (hj : 6 ≤ j) :
    excess G j = ((4:ℝ)^j)⁻¹ + 32^j * lap (lap G) (axis (2^(j-3))) := by
  simp [excess, not_lt.mpr hj]

theorem three_le_pow {j : ℕ} (hj : 6 ≤ j) : 3 ≤ 2^(j-3) :=
  (by norm_num : 3 ≤ 2^2).trans (Nat.pow_le_pow_right two_pos (by omega))

namespace Kernel

theorem excess_lower (h : Kernel G) (j : ℕ) : ((4:ℝ)^j)⁻¹ ≤ excess G j := by
  obtain hj | hj := lt_or_ge j 6
  · rw [excess_small hj]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [excess_large hj]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (h.inserted_nonneg _ (three_le_pow hj)))

theorem excess_pos (h : Kernel G) (j : ℕ) : 0 < excess G j :=
  (by positivity : (0:ℝ) < ((4:ℝ)^j)⁻¹).trans_le (h.excess_lower j)

theorem excess_bound (h : Kernel G) : ∃ C, ∀ j, excess G j ≤ C := by
  obtain ⟨C,hC⟩ := h.inserted_bound
  refine ⟨1 + 32768 * |C|, fun j => ?_⟩
  obtain hj | hj := lt_or_ge j 6
  · rw [excess_small hj]
    linarith [abs_nonneg C]
  · rw [excess_large hj]
    refine add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
    have h1 := hC _ (three_le_pow hj)
    rw [Nat.add_sub_cancel] at h1 ⊢
    have h2 : (((2^k : ℕ) : ℝ))^5 = 32^k := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h2] at h1
    calc (32:ℝ)^(k+3) * lap (lap G) (axis (2^k)) ≤ 32^(k+3) * (C / 32^k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 32768 * C := by
          rw [pow_add]
          field_simp
          norm_num
          ring
      _ ≤ 32768 * |C| := by gcongr; exact le_abs_self C

theorem excess_step (h : Kernel G) : ∃ C, 1 ≤ C ∧ ∀ j, excess G (j+1) ≤ C * excess G j := by
  obtain ⟨C,hC⟩ := h.excess_bound
  refine ⟨max C 32, (by norm_num : (1:ℝ) ≤ 32).trans (le_max_right _ _), fun j => ?_⟩
  obtain hj | hj := lt_or_ge j 6
  · rw [excess_small hj, mul_one]
    exact (hC _).trans (le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.excess_pos j).le)
    rw [excess_large hj, excess_large (hj.trans (Nat.le_succ j)), mul_add]
    refine add_le_add ?_ ?_
    · rw [pow_succ, mul_inv]
      nlinarith [show (0:ℝ) < ((4:ℝ)^j)⁻¹ by positivity]
    · have h1 := h.inserted_axial _ (2^(j+1-3)) (three_le_pow hj)
        (Nat.pow_le_pow_right two_pos (by omega))
      calc (32:ℝ)^(j+1) * lap (lap G) (axis (2^(j+1-3)))
          ≤ 32^(j+1) * lap (lap G) (axis (2^(j-3))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring

theorem scaled_pos (h : Kernel G) (j : ℕ) : 0 < scaled G j :=
  mul_pos (by positivity) (h.axial_pos _)

theorem scaled_bound (h : Kernel G) : ∃ C, ∀ j, scaled G j ≤ C := by
  obtain ⟨C,hC⟩ := h.infrared
  have hC0 : 0 ≤ C := by
    have := (h.nonneg 0).trans (hC 0)
    rwa [rad_zero, Nat.cast_zero, add_zero, div_one] at this
  refine ⟨C, fun j => ?_⟩
  have h1 := hC (axis (2^j))
  rw [rad_axis, le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  rw [scaled]
  nlinarith [h.axial_pos (2^j)]

theorem scaled_step (h : Kernel G) (j : ℕ) : scaled G (j+1) ≤ 2 * scaled G j := by
  rw [scaled, scaled, ← mul_assoc, pow_succ']
  exact mul_le_mul_of_nonneg_left (h.axial (Nat.pow_le_pow_right two_pos (Nat.le_succ j)))
    (by positivity)

/-- The box sum in dyadic shells. -/
theorem box_sum (h : Kernel G) : ∃ C, 0 ≤ C ∧ ∀ j,
    ∑ x ∈ box (2^j), G x ≤ C * ∑ l ∈ Finset.range (j+1), 4^l * scaled G l := by
  have ha := h.scaled_pos 0
  have h0 : 0 ≤ 27 * G (axis 0) := mul_nonneg (by norm_num) (h.nonneg _)
  have key (j : ℕ) : ∑ x ∈ box (2^j), G x ≤
      27 * G (axis 0) + 125 * ∑ l ∈ Finset.range j, 4^l * scaled G l := by
    induction j with
    | zero =>
      have h1 : ∑ x ∈ box (2^0), G x ≤ (box (2^0)).card • G (axis 0) :=
        Finset.sum_le_card_nsmul _ _ _ fun x _ => (h.dominated x).trans (h.axial (Nat.zero_le _))
      rw [nsmul_eq_mul, card_box] at h1
      norm_num at h1 ⊢
      exact h1
    | succ j ih =>
      have hs : box (2^j) ⊆ box (2^(j+1)) := fun x hx => mem_box_iff.mpr
        ((mem_box_iff.mp hx).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ j)))
      rw [← Finset.sum_sdiff hs, Finset.sum_range_succ, mul_add, add_comm, ← add_assoc]
      refine add_le_add ih ?_
      have h1 : ∑ x ∈ box (2^(j+1)) \ box (2^j), G x ≤
          (box (2^(j+1)) \ box (2^j)).card • G (axis (2^j)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun x hx => (h.dominated x).trans (h.axial ?_)
        have := (Finset.mem_sdiff.mp hx).2
        rw [mem_box_iff] at this
        exact (not_le.mp this).le
      have h2 : ((box (2^(j+1)) \ box (2^j)).card : ℝ) ≤ 125 * 8^j := by
        refine (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans ?_
        rw [card_box]
        calc (2*((2^(j+1) : ℕ):ℝ)+1)^3 ≤ (5*2^j)^3 := by
              gcongr
              push_cast
              rw [pow_succ]
              linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := j)]
          _ = 125 * 8^j := by
              rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]
              norm_num
      rw [nsmul_eq_mul] at h1
      refine (h1.trans (mul_le_mul_of_nonneg_right h2 (h.nonneg _))).trans_eq ?_
      rw [scaled, show (8:ℝ) = 4 * 2 by norm_num, mul_pow]
      ring
  refine ⟨125 + 27 * G (axis 0) / scaled G 0, by positivity, fun j => (key j).trans ?_⟩
  have h1 : scaled G 0 ≤ ∑ l ∈ Finset.range (j+1), 4^l * scaled G l := by
    simpa using Finset.single_le_sum (f := fun l => (4:ℝ)^l * scaled G l)
      (fun l _ => mul_nonneg (by positivity) (h.scaled_pos l).le)
      (Finset.mem_range.mpr (Nat.succ_pos j))
  have h2 : 27 * G (axis 0) ≤
      27 * G (axis 0) / scaled G 0 * ∑ l ∈ Finset.range (j+1), 4^l * scaled G l := by
    calc _ = 27 * G (axis 0) / scaled G 0 * scaled G 0 := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg h0 ha.le)
  have h3 : ∑ l ∈ Finset.range j, 4^l * scaled G l ≤
      ∑ l ∈ Finset.range (j+1), 4^l * scaled G l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
      fun l _ _ => mul_nonneg (by positivity) (h.scaled_pos l).le
  linarith

theorem abs_scaled (h : Kernel G) : ∃ C, ∀ j, |scaled G j| ≤ C := by
  obtain ⟨C,hC⟩ := h.scaled_bound
  exact ⟨C, fun j => (abs_of_pos (h.scaled_pos j)).trans_le (hC j)⟩

theorem abs_excess (h : Kernel G) : ∃ C, ∀ j, |excess G j| ≤ C := by
  obtain ⟨C,hC⟩ := h.excess_bound
  exact ⟨C, fun j => (abs_of_pos (h.excess_pos j)).trans_le (hC j)⟩

/-- The box sum against the smoothed amplitude, uniformly in the ratio. -/
theorem box_average (h : Kernel G) : ∃ C, 0 ≤ C ∧ ∀ ρ, 1/2 ≤ ρ → ρ < 1 → ∀ j,
    ∑ x ∈ box (2^j), G x ≤ C * 4^j * average ρ (scaled G) j := by
  obtain ⟨C,hC0,hC⟩ := h.box_sum
  obtain ⟨B,hB⟩ := h.abs_scaled
  refine ⟨C, hC0, fun ρ h0 h1 j => (hC j).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hρ : 0 ≤ ρ := (by norm_num : (0:ℝ) ≤ 1/2).trans h0
  have hs := summable_average hρ h1 hB j
  rw [average, ← tsum_mul_left]
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) ((hs.mul_left _).sum_le_tsum
    (Finset.range (j+1)) fun l _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg hρ _) (h.scaled_pos l).le))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.scaled_pos l).le
  have hl' : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl'
  rw [show Nat.dist l (l+m) = m by simp only [Nat.dist]; omega, pow_add, mul_assoc]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← mul_pow]
  exact one_le_pow₀ (by linarith)

end Kernel
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
