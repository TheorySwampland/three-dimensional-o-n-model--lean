module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Row

/-! The pointwise bound of the covariance of two amplitudes, at every distance and at the
smoothed scales of a record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem amp_link_nonneg (h : Setting β ν i j) (x y : Site) :
    0 ≤ link ν.toMeasure (amp i j x) (amp i j y) := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  rw [link_amp h.state h.ne]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith))
    ((profile h.state h.ne).double_charge_nonneg _)

theorem amp_link_le (h : Setting β ν i j) (x y : Site) :
    link ν.toMeasure (amp i j x) (amp i j y) ≤ double i j ν (radius (y - x)) ^ 2 := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hq : ((N:ℝ) - 2) / (2 * N) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [link_amp h.state h.ne, double_sq h.state h.ne]
  exact (mul_le_of_le_one_left ((profile h.state h.ne).double_charge_nonneg _) hq).trans
    (charge_le_axis h.state h.ne two_ne_zero _)

/-- At a record the covariance is bounded at every scale up to the distance. -/
theorem amp_link_record (h : Setting β ν i j) {ρ : ℝ} (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, IsRecord (double i j ν) ρ C₀ R → ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ x y : Site,
      l ≤ max 1 (radius (y - x)) →
        link ν.toMeasure (amp i j x) (amp i j y) ≤ C * (((R:ℝ) / l) ^ ρ * double i j ν R) ^ 2 := by
  have p := profile h.state h.ne
  have hb₁ := p.double_pos 1
  let m := max 1 (double i j ν 0 / double i j ν 1)
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨(m * (|C₀| + 1)) ^ 2, by positivity, fun R hrec l hl hlR x y hxy => ?_⟩
  have hb := p.double_pos R
  have hl₀ : (0:ℝ) < l := by exact_mod_cast hl
  have h1 : double i j ν (radius (y - x)) ≤ m * double i j ν l := by
    rcases Nat.eq_zero_or_pos (radius (y - x)) with h0 | h0
    · rw [h0] at hxy ⊢
      have : l = 1 := by omega
      subst this
      rw [← div_le_iff₀ hb₁]
      exact le_max_right _ _
    · exact (p.double_anti (by omega)).trans (le_mul_of_one_le_left (p.double_pos _).le hm)
  have h2 : double i j ν l ≤ (|C₀| + 1) * (((R:ℝ) / l) ^ ρ * double i j ν R) := by
    refine (hrec l hl hlR).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (by positivity)
  calc _ ≤ double i j ν (radius (y - x)) ^ 2 := amp_link_le h x y
    _ ≤ (m * ((|C₀| + 1) * (((R:ℝ) / l) ^ ρ * double i j ν R))) ^ 2 :=
      pow_le_pow_left₀ (p.double_pos _).le (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) 2
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
