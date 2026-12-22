module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-!
# Local averages in large-charge/dipole.md (2)

The magnetic scale uses the sliding susceptibility bound. Comparison at
a fixed ratio of radii needs only monotonicity of the two box sums.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem volume_pos (r : ℕ) : 0 < ((box r).card : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (Critical.succ_cube_le_card_box r))

theorem magnetic_pos (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) : 0 < magnetic ν l :=
  div_pos (Threshold.boxSum_pos hν l) (volume_pos l)

theorem harmonic_pos (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) : 0 < harmonic ν l :=
  div_pos (Charge.mass_pos hν l) (volume_pos l)

private theorem density_le (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 0 < r) :
    boxSum ν r / (r : ℝ)^3 ≤ 27 * magnetic ν r := by
  have hcard : ((box r).card : ℝ) ≤ 27 * (r : ℝ)^3 := by
    rw [Pressure.box_card]
    push_cast
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (pow_le_pow_left₀ (by positivity)
      (show 2 * (r : ℝ) + 1 ≤ 3 * r by linarith) 3).trans_eq (by ring)
  rw [magnetic, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (volume_pos r)]
  exact (mul_le_mul_of_nonneg_left hcard (Threshold.boxSum_pos hν r).le).trans_eq (by ring)

/-- In the exact cube-volume normalization, going from s to l costs a
factor at most a constant times s/l, uniformly in the two radii. -/
theorem magnetic_scale (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s l : ℕ, 0 < s → s ≤ l →
      magnetic ν l ≤ C * ((s : ℝ) / l) * magnetic ν s := by
  have hC := slidingConstant_pos
  refine ⟨27 * slidingConstant, by positivity, ?_⟩
  intro s l hs hsl
  have hl := hs.trans_le hsl
  have hcard : (l : ℝ)^3 ≤ (box l).card := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ l) 3).trans (Critical.succ_cube_le_card_box l)
  calc
    _ ≤ boxSum ν l / (l : ℝ)^3 :=
      div_le_div_of_nonneg_left (Threshold.boxSum_pos hν l).le (by positivity) hcard
    _ = (boxSum ν l / (l : ℝ)^2) / l := by field_simp
    _ ≤ (slidingConstant * (boxSum ν s / (s : ℝ)^2)) / l :=
      div_le_div_of_nonneg_right (Threshold.boxSum_scale hν hs hsl) (by positivity)
    _ = slidingConstant * ((s : ℝ) / l) * (boxSum ν s / (s : ℝ)^3) := by field_simp
    _ ≤ slidingConstant * ((s : ℝ) / l) * (27 * magnetic ν s) :=
      mul_le_mul_of_nonneg_left (density_le hν hs) (by positivity)
    _ = _ := by ring

private theorem average_le_mul {X : ℕ → ℝ} (hx : Monotone X) (hp : ∀ r, 0 < X r)
    (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ r l : ℕ, 0 < r → r ≤ l → l ≤ M*r →
      X r / (box r).card ≤ C * (X l / (box l).card) := by
  refine ⟨((M : ℝ) + 1)^3, by positivity, ?_⟩
  intro r l _ hrl hl
  have hc : ((box l).card : ℝ) ≤ ((M : ℝ) + 1)^3 * (box r).card := by
    rw [Pressure.box_card, Pressure.box_card]
    push_cast
    rw [← mul_pow]
    have hl' : (l : ℝ) ≤ M * (r : ℝ) := by exact_mod_cast hl
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hl', Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) r]
  rw [← mul_div_assoc, div_le_div_iff₀ (volume_pos r) (volume_pos l)]
  exact (mul_le_mul (hx hrl) hc (volume_pos l).le (hp l).le).trans_eq (by ring)

theorem magnetic_le_mul (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r l : ℕ, 0 < r → r ≤ l → l ≤ M*r →
      magnetic ν r ≤ C * magnetic ν l :=
  average_le_mul (Threshold.boxSum_mono hν) (Threshold.boxSum_pos hν) M

theorem harmonic_le_mul (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r l : ℕ, 0 < r → r ≤ l → l ≤ M*r →
      harmonic ν r ≤ C * harmonic ν l :=
  average_le_mul (Charge.mass_mono hν) (Charge.mass_pos hν) M

theorem magnetic_far (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → ∀ x y : Site, (l : ℝ) ≤ M * dist x y →
      twoPoint ν (x-y) ≤ C * magnetic ν l := by
  have hp := pointDecayConstant_pos
  refine ⟨pointDecayConstant * ((M+1 : ℕ) : ℝ)^3 * 27, by positivity, ?_⟩
  intro l hl x y h
  have hx : (l : ℝ) ≤ ((M+1 : ℕ) : ℝ) * ‖x-y‖ := by
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (norm_nonneg _))
  rw [mul_assoc _ 27]
  exact (Threshold.twoPoint_le_density hν hl (Nat.succ_pos M) hx).trans
    (mul_le_mul_of_nonneg_left (density_le hν hl) (by positivity))

/-- The row bound is uniform in the center of the averaging box and in
the other endpoint, which need not be separated. -/
theorem magnetic_sum (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → ∀ x y : Site,
      (∑ z ∈ box l, twoPoint ν (x-(y+z))) ≤ C * boxSum ν l := by
  have hp := slidingConstant_pos
  refine ⟨32 * slidingConstant, by positivity, ?_⟩
  intro l hl x y
  have hd : boxSum ν (2*l) ≤ 4 * slidingConstant * boxSum ν l := by
    have h := Threshold.boxSum_scale hν hl (show l ≤ 2*l by omega)
    refine ((div_le_iff₀ (by positivity)).mp h).trans_eq ?_
    push_cast
    field_simp
    norm_num
  calc
    _ = ∑ z ∈ box l, twoPoint ν (y-x+z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [show x-(y+z) = -(y-x+z) by abel, Threshold.twoPoint_neg hν]
    _ ≤ 8 * boxSum ν (2*l) := Critical.shifted_box_le (Threshold.state_of_free hν).stationary
      (Threshold.twoPoint_nonneg hν) l (y-x)
    _ ≤ _ := by linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
