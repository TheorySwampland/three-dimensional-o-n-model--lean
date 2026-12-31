module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Scale

/-! An order-`p` bound at the center of a table from translated
order-`P` bounds and first moments of high mixed differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open MeasureTheory
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p P k n : ℕ}

def constant (p k : ℕ) : ℝ := (1 + 2 * loss p k) * factor p k

theorem constant_pos (p k : ℕ) : 0 < constant p k :=
  mul_pos (add_pos zero_lt_one (mul_pos zero_lt_two (loss_pos ..))) (factor_pos ..)

/-- The required first moments can be restricted to exactly one high
order for each output word. The bound is uniform over the words. -/
theorem point {hp : 0 < p} {hP : 0 < P} (hle : 2*p ≤ P) (hn : width p k ≤ n)
    {F : Table C(Ω, ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hh : Bound (cost μ hP) (n/8) F B) (I : List (Fin 3)) (hi : I.length ≤ k)
    (hl : ∀ J : List (Fin 3), J.length = order p k + I.length →
      Bound (cost μ Nat.one_pos) (n/8) (mixed J F) (B / (n:ℝ)^J.length)) :
    cost μ hp (mixed I F 0) ≤ constant p k * B / (n:ℝ)^I.length := by
  obtain ⟨m,hm,hu⟩ := select hn
  have hn₀ : 0 < n := (width_pos p k).trans hn
  let A := factor p k * (B / (n:ℝ)^I.length)
  have hA : 0 ≤ A := mul_nonneg (factor_pos ..).le (by positivity)
  let S (j : ℕ) := smooth (2^j) I (order p k) (mixed I F) 0
  have hS : S 0 = mixed I F 0 := by
    unfold S
    rw [pow_zero, smooth_unit I (mixed I F) (order_pos hp k)]
  have h₁ (j : ℕ) (hj : j ≤ m) :
      cost μ Nat.one_pos (mixed I F 0 - S j) ≤ A * ((2:ℝ)^j/2^m)^order p k := by
    have hfit := fit hi hj hm
    have hs : 0 + order p k * (2^j * I.length) ≤ n / 8 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) 0).trans hfit
    refine le_trans ?_ (scale_low hi hm hB j)
    refine (mixed_error (q := cost μ Nat.one_pos) (r := 0) (I := I) (F := F)
      (by positivity : 0 < (2:ℕ)^j) ?_).center
    intro J hJ
    exact (hl J hJ).mono hs (by rw [hJ])
  have h₂ (j : ℕ) (hj : j ≤ m) :
      cost μ hP (S j) ≤ A * ((2:ℝ)^m/2^j)^k := by
    exact (smooth_mixed (I := I) (by positivity : 0 < (2:ℕ)^j) hB
      (hh.mono (fit hi hj hm) le_rfl)).center.trans (scale_high hi hj hn₀ hu hB)
  refine (dyadic hle hA hS h₁ h₂).trans_eq ?_
  unfold constant A
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
