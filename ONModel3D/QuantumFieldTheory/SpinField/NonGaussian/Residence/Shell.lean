module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Each new dyadic shell in the mixed convolution costs at most a
constant times the geometric mean of the preceding axial square and
the charge-two box mass. This estimate includes the innermost shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open StatisticalMechanics.PhaseDiagram
open Bridge.Arm (IsVisit)

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β

theorem axis_lower : AxisLower β :=
  fun h => Charge.twoPoint_axis_le Threshold.free_boundary h

theorem point_bound {u v : Site} {h : ℕ}
    (hu : ∃ i, 4*h ≤ (u i).natAbs) (hv : ∃ j, 4*h ≤ (v j).natAbs) :
    Bridge.fourPoint μ 0 0 u v ≤ 4 * Real.sqrt (Charge.axial μ h) *
      (spinTwoPoint μ u + spinTwoPoint μ v) :=
  point_bound_of_axis axis_lower hu hv

theorem radius_gt_of_notMem {r : ℕ} {w : Site} (hw : w ∉ box r) : r < radius w := by
  by_contra! h
  apply hw
  apply (Pressure.box_mem_iff _ _).mpr
  intro i
  have : (w i).natAbs ≤ r :=
    (Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ i)).trans h
  omega

theorem radius_le_norm (w : Site) : (radius w : ℝ) ≤ ‖w‖ := by
  obtain ⟨i,hi⟩ := radius_coord w
  rw [hi]
  simpa [Int.norm_eq_abs] using norm_le_pi_norm w i

theorem envelope_sq_le {w : Site} {R : ℕ} (hw : w ∉ box R) :
    (R:ℝ)^3 * envelope β w ^ 2 ≤ 8000 * Charge.mass μ R := by
  let r := R/4
  have hν := Threshold.free_boundary (β := β)
  have hle := Charge.axial_upper_of_position hν (Charge.axial_le_kernel hν) r
  have hw' := radius_gt_of_notMem hw
  have hk : envelope β w ^ 2 ≤ 125 * (Charge.mass μ r / (box r).card) := by
    rw [envelope,Real.sq_sqrt (Charge.axial_nonneg hν _)]
    exact (Charge.axial_antitone hν (Nat.div_le_div_right hw'.le)).trans hle
  have hc : (R:ℝ)^3 ≤ 64 * ((box r).card : ℝ) := by
    have h : R^3 ≤ 64 * (box r).card := by
      rw [Pressure.box_card,show (64:ℕ) = 4^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by unfold r; omega) _
    exact_mod_cast h
  have hpos : 0 < ((box r).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos r)
  calc
    _ ≤ 64 * ((box r).card : ℝ) * (125 * (Charge.mass μ r / (box r).card)) :=
      mul_le_mul hc hk (sq_nonneg _) (by positivity)
    _ = 8000 * Charge.mass μ r := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Charge.mass_mono hν (by unfold r; omega)) (by norm_num)

private theorem shell_card (n : ℕ) :
    (((box (2^(n+1)) \ box (2^n)).card : ℝ)) ≤ 125 * (2:ℝ)^(3*n) := by
  refine (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans ?_
  rw [Pressure.box_card,pow_succ (2:ℕ) n,mul_comm 3 n,pow_mul,show (125:ℝ) = 5^3 by norm_num,← mul_pow]
  push_cast
  have h : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  linarith

variable {P : Site → ℝ}

theorem axialSquare_nonneg (P : Site → ℝ) (n : ℕ) : 0 ≤ axialSquare P n :=
  mul_nonneg (by positivity) (sq_nonneg _)

theorem shell_entry (hp : IsVisit β P)
    (hu : ∀ {v : ℕ} {x : Site}, (v:ℝ) ≤ ‖x‖ → P x ≤ P (Pi.single 0 (v:ℤ)))
    {w : Site} {n : ℕ} (hw : w ∉ box (2^n)) :
    (2:ℝ)^(3*n) * (envelope β w * P w) ≤
      100 * Real.sqrt (axialSquare P n * Charge.mass μ (2^n)) := by
  have hP : P w ≤ P (Pi.single 0 (↑(2^n : ℕ) : ℤ)) :=
    hu ((Nat.cast_le.mpr (radius_gt_of_notMem hw).le).trans (radius_le_norm w))
  have hk := envelope_sq_le (β := β) hw
  rw [Nat.cast_pow,Nat.cast_two,← pow_mul,mul_comm n] at hk
  have hY := Charge.mass_pos (Threshold.free_boundary (β := β)) (2^n)
  have ha := axialSquare_nonneg P n
  have hsq : (2:ℝ)^(3*n) * P w ^ 2 ≤ axialSquare P n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.pos _).le hP 2) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (100:ℝ),Real.sq_sqrt (mul_nonneg ha hY.le)]
  have hprod := mul_le_mul hk hsq (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
  linarith only [hprod,mul_nonneg ha hY.le]

theorem mixedSum_step (hp : IsVisit β P)
    (hu : ∀ {v : ℕ} {x : Site}, (v:ℝ) ≤ ‖x‖ → P x ≤ P (Pi.single 0 (v:ℤ))) (n : ℕ) :
    mixedSum β P (n+1) ≤ mixedSum β P n +
      12500 * Real.sqrt (axialSquare P n * Charge.mass μ (2^n)) := by
  let S := box (2^(n+1)) \ box (2^n)
  have hsub : box (2^n) ⊆ box (2^(n+1)) :=
    Critical.Cut.box_subset (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [mixedSum,mixedSum,← Finset.sum_sdiff (f := fun w => envelope β w * P w) hsub,add_comm]
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(3*n))
  rw [Finset.mul_sum]
  have h := Finset.sum_le_card_nsmul S _ _ (fun w hw =>
    shell_entry hp hu (Finset.mem_sdiff.mp hw).2)
  rw [nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (shell_card n) (by positivity)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
