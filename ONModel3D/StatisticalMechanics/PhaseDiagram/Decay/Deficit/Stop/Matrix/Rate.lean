module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Contract

/-! Polynomial budgets for the first-order failure test and for the entire threshold list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Filter


variable {κ p : ℝ} {n : ℕ}

theorem shrink_pos (κ : ℝ) (hn : 1 ≤ n) : 0 < shrink κ n := by
  unfold shrink
  positivity

theorem shrink_le (hκ : 0 < κ) (hn : 1 ≤ n) : shrink κ n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

theorem shrink_ge (hκ : κ ≤ 1) (hn : 1 ≤ n) : fee n ≤ shrink κ n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem shrink_small (hκ : 0 < κ) : Tendsto (shrink κ) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by linarith : 0 < κ/10000)).comp tendsto_natCast_atTop_atTop

theorem shrink_ten (κ : ℝ) (n : ℕ) : shrink κ n ^ 10 = radius κ n := by
  rw [shrink,radius,← Real.rpow_mul_natCast n.cast_nonneg]
  congr 1
  push_cast
  ring

theorem fee_pos (hn : 1 ≤ n) : 0 < fee n := by unfold fee; positivity

theorem shrink_fee (hn : 240 ≤ n) (hp : 20 ≤ p*κ/10^5) :
    30 * shrink κ n ^ (p/2) + fee n / 8 ≤ fee n / 4 := by
  have h₁ : (240:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1:ℝ) ≤ n := by linarith
  have h₃ : (0:ℝ) < n := by linarith
  have h₄ : shrink κ n ^ (p/2) ≤ fee n ^ 2 := by
    rw [shrink,fee,← Real.rpow_mul h₃.le,← Real.rpow_mul_natCast h₃.le]
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by push_cast; linarith)
  have h₅ : fee n ≤ 1/240 := by
    rw [fee,Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) h₁
  nlinarith [fee_pos (by omega : 1 ≤ n)]

theorem fixed_fee (hn : 240 ≤ n) (hκ : κ ≤ 1) :
    2*(n:ℝ)^(-4:ℝ) ≤ shrink κ n * (fee n/8) := by
  have h₁ := fee_pos (by omega : 1 ≤ n)
  have h₂ : (0:ℝ) < n := by positivity
  have h₃ : 2 * (n:ℝ)^(-4:ℝ) ≤ fee n * (fee n/8) := by
    have h₄ : (16:ℝ) ≤ (n:ℝ)^2 := by nlinarith [show (240:ℝ) ≤ n by exact_mod_cast hn]
    rw [fee,Real.rpow_neg_one,Real.rpow_neg h₂.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp
    linarith
  exact h₃.trans (mul_le_mul_of_nonneg_right (shrink_ge hκ (by omega)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
