module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Shell

/-! The bounds away from the origin in summable/laplacian.md, relative to the
energy of a delayed dyadic scale. Near the origin the energy is set to one, so
that the bounds hold on all scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Radial (rad path rad_axis mem_box_iff rad_add_le rad_neg rad_eq_zero)
open Infrared (step)

/-- A lattice kernel dominated by its decreasing axial values. -/
structure Decaying (D : Site → ℝ) : Prop where
  nonneg : ∀ t : ℕ, 3 ≤ t → 0 ≤ D (axis t)
  axial : ∀ s t : ℕ, 3 ≤ s → s ≤ t → D (axis t) ≤ D (axis s)
  bound : ∃ C, ∀ t : ℕ, 3 ≤ t → D (axis t) ≤ C / (t:ℝ)^5
  dominated : ∀ x, 3 ≤ rad x → |D x| ≤ D (axis (rad x))
  slope : ∃ C, ∀ x k, 8 ≤ rad x →
    |D (x + step k) - D x| ≤ C / rad x * D (axis (rad x / 4))

/-- The energy of a dyadic scale. -/
def energy (D : Site → ℝ) (j : ℕ) : ℝ :=
  if j < 6 then 1 else ((4:ℝ)^j)⁻¹ + 32^j * D (axis (2^(j-3)))

variable {D : Site → ℝ}

theorem energy_small {j : ℕ} (hj : j < 6) : energy D j = 1 := ite_eq_left hj

theorem energy_large {j : ℕ} (hj : 6 ≤ j) :
    energy D j = ((4:ℝ)^j)⁻¹ + 32^j * D (axis (2^(j-3))) := ite_eq_right (by omega)

theorem eight_le_pow {j : ℕ} (hj : 6 ≤ j) : 8 ≤ 2^(j-3) :=
  (show 8 = 2^3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)

theorem Decaying.axial_le_energy (h : Decaying D) {j : ℕ} (hj : 6 ≤ j) :
    0 ≤ D (axis (2^(j-3))) ∧ 32^j * D (axis (2^(j-3))) ≤ energy D j := by
  have := eight_le_pow hj
  refine ⟨h.nonneg _ (by omega), ?_⟩
  rw [energy_large hj]
  have : (0:ℝ) ≤ ((4:ℝ)^j)⁻¹ := by positivity
  linarith

theorem Decaying.regular (h : Decaying D) : Regular (energy D) := by
  have hinv (j : ℕ) : ((4:ℝ)^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨C,hC⟩ := h.bound
  have hb j : energy D j ≤ 1 + |C| * 2^15 := by
    rcases lt_or_ge j 6 with hj | hj
    · rw [energy_small hj]; linarith [show 0 ≤ |C| * 2^15 by positivity]
    · rw [energy_large hj]
      refine add_le_add (hinv j) ?_
      have h8 := eight_le_pow hj
      have hp : (32:ℝ)^j = ((2:ℝ)^(j-3))^5 * 2^15 := by
        rw [← pow_mul, ← pow_add, show (32:ℝ) = 2^5 by norm_num, ← pow_mul]
        congr 1; omega
      have h1 := (hC _ (show 3 ≤ 2^(j-3) by omega)).trans
        (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
      push_cast at h1
      calc (32:ℝ)^j * D (axis (2^(j-3))) ≤ 32^j * (|C| / ((2:ℝ)^(j-3))^5) := by gcongr
        _ = |C| * 2^15 := by rw [hp]; field_simp
  have hpos j : 0 < energy D j := by
    rcases lt_or_ge j 6 with hj | hj
    · rw [energy_small hj]; norm_num
    · rw [energy_large hj]
      have := (h.axial_le_energy hj).1
      positivity
  refine ⟨fun j => ?_, ⟨_,hb⟩, 1 + |C| * 2^15 + 32, by linarith [show 0 ≤ |C| * 2^15 by positivity],
    fun j => ?_⟩
  · rcases lt_or_ge j 6 with hj | hj
    · rw [energy_small hj]; exact hinv j
    · rw [energy_large hj]
      have := (h.axial_le_energy hj).1
      exact le_add_of_nonneg_right (by positivity)
  · rcases lt_or_ge j 6 with hj | hj
    · rw [energy_small hj]; linarith [hb (j+1)]
    · have h1 : energy D (j+1) ≤ 32 * energy D j := by
        rw [energy_large hj, energy_large (by omega : 6 ≤ j+1)]
        have h8 := eight_le_pow hj
        have h2 := h.axial (2^(j-3)) (2^(j+1-3)) (by omega)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h3 : ((4:ℝ)^(j+1))⁻¹ ≤ 32 * ((4:ℝ)^j)⁻¹ := by
          rw [pow_succ, mul_inv]; nlinarith [show 0 < ((4:ℝ)^j)⁻¹ by positivity]
        have h4 : (32:ℝ)^(j+1) * D (axis (2^(j+1-3))) ≤ 32 * (32^j * D (axis (2^(j-3)))) := by
          rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 32^j by positivity)]
        linarith
      nlinarith [hpos j, show 0 ≤ |C| * 2^15 by positivity]

theorem Decaying.global (h : Decaying D) : ∃ M, 0 ≤ M ∧ ∀ x, |D x| ≤ M := by
  have hs : 0 ≤ ∑ x ∈ box 3, |D x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have h3 := h.nonneg 3 le_rfl
  refine ⟨D (axis 3) + ∑ x ∈ box 3, |D x|, by positivity, fun x => ?_⟩
  rcases le_total 3 (rad x) with hx | hx
  · exact (h.dominated x hx).trans ((h.axial 3 _ le_rfl hx).trans (by linarith))
  · have := Finset.single_le_sum (f := fun x => |D x|) (fun x _ => abs_nonneg _)
      (mem_box_iff.2 hx)
    linarith

theorem pow_split {l i : ℕ} (hi : l + 6 ≤ i) : 2^i = 2^l * (8 * 2^(i-l-3)) := by
  rw [show 8 = 2^3 by norm_num, ← pow_add, ← pow_add]
  congr 1; omega

/-- A value at distance comparable with the scale. -/
theorem Decaying.point (h : Decaying D) (l : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i p,
    (l + 6 ≤ i → 2^i ≤ 2^l * rad p) → (32:ℝ)^i * |D p| ≤ C * energy D (i-l) := by
  obtain ⟨M,hM,hD⟩ := h.global
  refine ⟨32^(l+6) * M + 32^l, by positivity, fun i p hp => ?_⟩
  rcases lt_or_ge i (l+6) with hi | hi
  · rw [energy_small (by omega), mul_one]
    have : (32:ℝ)^i * |D p| ≤ 32^(l+6) * M := by
      gcongr
      · norm_num
      · exact hD p
    linarith [show (0:ℝ) < 32^l by positivity]
  · have h6 : 6 ≤ i-l := by omega
    have h8 := eight_le_pow h6
    have h1 := hp hi
    rw [pow_split hi] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
    have h3 := (h.dominated p (by omega)).trans
      (h.axial (2^(i-l-3)) (rad p) (by omega) (by omega))
    obtain ⟨h4,h5⟩ := h.axial_le_energy h6
    calc (32:ℝ)^i * |D p| ≤ 32^i * D (axis (2^(i-l-3))) := by gcongr
      _ = 32^l * (32^(i-l) * D (axis (2^(i-l-3)))) := by
        rw [← mul_assoc, ← pow_add, show l+(i-l) = i by omega]
      _ ≤ 32^l * energy D (i-l) := by gcongr
      _ ≤ _ := by
        have := (h.regular.pos (i-l)).le
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- The difference of two values gains the ratio of the distance and the scale. -/
theorem Decaying.pair (h : Decaying D) (l : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i p q,
    (l + 6 ≤ i → 2^i + 2^l * rad (q-p) ≤ 2^l * rad p) →
      (32:ℝ)^i * |D q - D p| ≤ C * (rad (q-p) / 2^i) * energy D (i-l) := by
  obtain ⟨M,hM,hD⟩ := h.global
  obtain ⟨C,hC⟩ := h.slope
  refine ⟨32^(l+6) * 2^(l+6) * (2*M) + 3 * |C| * 2^l * 32^l, by positivity, fun i p q hp => ?_⟩
  have hE := (h.regular.pos (i-l)).le
  rcases lt_or_ge i (l+6) with hi | hi
  · rcases Nat.eq_zero_or_pos (rad (q-p)) with h0 | h0
    · rw [rad_eq_zero, sub_eq_zero] at h0
      simp [h0]
    · rw [energy_small (by omega), mul_one]
      have h1 : (1:ℝ) ≤ rad (q-p) := by exact_mod_cast h0
      have h2 : (1:ℝ) ≤ 2^(l+6) * (rad (q-p) / 2^i) := by
        rw [← mul_div_assoc, one_le_div (by positivity)]
        have : (2:ℝ)^i ≤ 2^(l+6) := pow_le_pow_right₀ (by norm_num) hi.le
        nlinarith [show (0:ℝ) < 2^(l+6) by positivity]
      have h3 : |D q - D p| ≤ 2*M := (abs_sub _ _).trans (by linarith [hD q, hD p])
      have h4 : (32:ℝ)^i * |D q - D p| ≤ 32^(l+6) * (2*M) := by
        gcongr
        norm_num
      have h5 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 32^(l+6) * (2*M) by positivity)
      have h6 : 0 ≤ 3 * |C| * 2^l * 32^l * ((rad (q-p):ℝ) / 2^i) := by positivity
      nlinarith
  · have h6 : 6 ≤ i-l := by omega
    have h8 := eight_le_pow h6
    obtain ⟨h4,h5⟩ := h.axial_le_energy h6
    have hw (w : Site) (k : Fin 3) (hr : rad (w-p) ≤ rad (q-p)) :
        |D (w + step k) - D w| ≤ |C| * 2^l / 2^i * D (axis (2^(i-l-3))) := by
      have h1 : rad p ≤ rad w + rad (q-p) := by
        have := rad_add_le w (-(w-p))
        rw [rad_neg, show w + -(w-p) = p by abel] at this
        omega
      have h2 : 2^i ≤ 2^l * rad w := by
        have := Nat.mul_le_mul_left (2^l) h1
        have := hp hi
        rw [mul_add] at *
        omega
      have h3 := h2
      rw [pow_split hi] at h3
      have h3 := Nat.le_of_mul_le_mul_left h3 (by positivity)
      have hw0 : (0:ℝ) < rad w := by exact_mod_cast (show 0 < rad w by omega)
      have h7 : C / rad w ≤ |C| * 2^l / 2^i := by
        refine (div_le_div_of_nonneg_right (le_abs_self C) hw0.le).trans ?_
        rw [div_le_div_iff₀ hw0 (by positivity), mul_assoc]
        gcongr
        exact_mod_cast h2
      exact (hC w k (by omega)).trans (mul_le_mul h7
        (h.axial _ _ (by omega) (by omega)) (h.nonneg _ (by omega)) (by positivity))
    have h1 := path (f := D) (y := p) (r := rad (q-p)) (by positivity) hw (q-p) le_rfl
    rw [add_sub_cancel] at h1
    calc (32:ℝ)^i * |D q - D p|
        ≤ 32^i * (3 * rad (q-p) * (|C| * 2^l / 2^i * D (axis (2^(i-l-3))))) := by gcongr
      _ = 3 * |C| * 2^l * 32^l * (rad (q-p) / 2^i) * (32^(i-l) * D (axis (2^(i-l-3)))) := by
        rw [show (32:ℝ)^i = 32^l * 32^(i-l) by rw [← pow_add]; congr 1; omega]
        ring
      _ ≤ 3 * |C| * 2^l * 32^l * (rad (q-p) / 2^i) * energy D (i-l) := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
