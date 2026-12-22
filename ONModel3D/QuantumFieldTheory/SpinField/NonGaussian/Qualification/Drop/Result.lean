module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LayerMixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform fixed-multiple decay on the magnetic axis. The dyadic
summation uses mixing to discard the last scale. No assumption on the
ratio of the box sum to the axial value is made at any scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Filter MeasureTheory Threshold
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}

theorem axial_tail (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (n : ℕ) :
    axial ν (256*r*m^7) ≤ 4000000 / (m : ℝ) * axial ν r +
      axial ν (256*r*(2^n*m)^7) := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (axial_nonneg hν _))
  | succ n ih =>
    have h := ih (m := 2*m) (by positivity)
    have he : 4000000 / (↑(2*m : ℕ) : ℝ) = 2000000 / (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_two]
      ring
    rw [he] at h
    rw [pow_succ (2 : ℕ) n, mul_assoc (2^n), show 4000000 / (m : ℝ) * axial ν r =
      2 * (2000000 / (m : ℝ) * axial ν r) by ring]
    linarith only [h, axial_doubling hν hr hm]

theorem axial_tendsto_zero (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (axial ν) atTop (𝓝 0) := by
  obtain ⟨hr, hs, _⟩ := reflected hν
  have hi : Function.Injective (fun i : ℕ => (Pi.single 0 (i : ℤ) : Site)) := by
    intro i j h
    simpa only [Pi.single_eq_same, Nat.cast_inj] using congrFun h 0
  exact (Critical.spinTwoPoint_tendsto_zero hr hs).comp
    (hi.tendsto_cofinite.mono_left atTop_le_cofinite)

/-- A uniform power gain relative to the actual value g(r). -/
theorem axial_power_gain (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) ≤ 4000000 / (m : ℝ) * axial ν r := by
  have hx : Tendsto (fun n : ℕ => 256*r*(2^n*m)^7) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
    intro n
    exact (Nat.le_mul_of_pos_right (2^n) hm).trans
      ((Nat.le_self_pow (by decide : 7 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have h := ((axial_tendsto_zero hν).comp hx).const_add (4000000 / (m : ℝ) * axial ν r)
  rw [add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall (axial_tail hν hr hm))

/-- One multiplier works for every positive integer radius, including
those without any prescribed shell increment. -/
theorem fixed_axial_drop (hν : IsFreeBoundaryState betaChi ν) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℕ, 0 < B ∧ ∀ r : ℕ, 0 < r → A * axial ν (B*r) ≤ axial ν r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (A * 4000000)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' := Nat.cast_pos.mp hp
  refine ⟨256*m^7, by positivity, fun r hr => ?_⟩
  rw [show 256*m^7*r = 256*r*m^7 by ring]
  refine (mul_le_mul_of_nonneg_left (axial_power_gain hν hr hm') hA.le).trans ?_
  rw [← mul_assoc, ← mul_div_assoc]
  exact mul_le_of_le_one_left (axial_nonneg hν _) ((div_le_one hp).mpr hm.le)

/-- The drop required in the two-window argument for the reverse
comparison, simultaneously on all the dyadic scales. -/
theorem residence_drop (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, 8 * axial ν (B*(5*2^i)) ≤ axial ν (5*2^i) := by
  obtain ⟨B, hB, h⟩ := fixed_axial_drop hν (by norm_num : (0 : ℝ) < 8)
  exact ⟨B, hB, fun i => h _ (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
