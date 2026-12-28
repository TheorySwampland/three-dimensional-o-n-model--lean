module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single relative axial drop for every reflected magnetic state.
The secant comparison is made at twice the outer radius, so no
lower estimate is needed at the starting point of the increment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop

open MeasureTheory Critical.Drop

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ}

private theorem earlier (hν : Regular ν) {s t r : ℕ} (h : s+r ≤ t) :
    (r : ℝ) * (axial ν t - axial ν (t+1)) ≤ axial ν s - axial ν (s+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hd := plane_sum_drop hν (fun _ : Unit => (0 : Site)) (fun _ => rfl)
      (show s+r ≤ t by omega) 1
    simp [planeDiff] at hd
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [hd, ih (by omega)]

/-- The same coefficient works for every component count and temperature.
It also applies to inner radii of only one lattice step. -/
theorem axial_gain :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)},
      Regular ν → ∀ {R s r : ℕ}, 0 < R → s+r ≤ 2*R →
        c * ((r : ℝ) / R) * axial ν (2*R) ≤ axial ν s - axial ν (s+r) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * 4000000 : ℝ)
  have hp : 0 < (m : ℝ) := lt_trans (by norm_num) hm
  have hhalf : 4000000 / (m : ℝ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [hm])
  let B := 256 * 2 * m^7
  have hB : 0 < B := by unfold B; have := Nat.cast_pos.mp hp; positivity
  refine ⟨1 / (2 * (B : ℝ)), by positivity, ?_⟩
  intro N ν hν R s r hR h
  have hdrop := (axial_power_gain hν (Nat.mul_pos (by decide : 0 < 2) hR)
    (Nat.cast_pos.mp hp)).trans (mul_le_mul_of_nonneg_right hhalf (hν.axial_nonneg _))
  rw [show 256*(2*R)*m^7 = B*R by unfold B; ring] at hdrop
  have hu := (hν.axial_antitone (Nat.le_add_left (B*R) (2*R))).trans hdrop
  have hb := axial_block hν (2*R) 1 (B*R)
  rw [mul_one, Nat.cast_mul] at hb
  refine le_trans ?_ (earlier hν h)
  rw [show 1 / (2 * (B : ℝ)) * ((r : ℝ) / R) * axial ν (2*R) =
    (r : ℝ) * (axial ν (2*R) / (2 * B * R)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb, hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop
