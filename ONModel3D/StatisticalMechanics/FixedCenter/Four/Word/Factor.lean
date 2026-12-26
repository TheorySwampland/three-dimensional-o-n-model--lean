module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Stable

/-! Uniform constants for a family of words. The cost of transport is a fixed power of the logarithmic cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

def factor (N : ℕ+) (β : ℝ) (m : ℕ) :=
  Raise.constant N ^ m * 2 ^ (4 * m) * Real.exp (Elevate.cost β * m) *
    (2 * (m + 1 : ℝ)) ^ m

def overhead (N : ℕ+) (β : ℝ) (k m : ℕ) (L : ℝ) :=
  factor N β m * L ^ (7 * m + 8 * k)

def shift (N : ℕ+) (β : ℝ) (k m : ℕ) (v : ℝ) :=
  v * overhead N β k m (Real.log (2 / v)) * (m + 1 : ℝ)

theorem factor_pos (N : ℕ+) (β : ℝ) (m : ℕ) : 0 < factor N β m := by
  have h := Raise.constant_pos N
  unfold factor
  positivity

theorem overhead_pos (N : ℕ+) (β : ℝ) (k m : ℕ) (hL : 4 ≤ L) :
    0 < overhead N β k m L :=
  mul_pos (factor_pos _ _ _) (pow_pos (Elevate.cutoff_pos hL) _)

theorem volumePrice_le (N : ℕ+) (hx : X.card ≤ m) (hy : Y.card ≤ m) :
    volumePrice N X Y ≤ Raise.constant N ^ m * 2 ^ (4 * m) := by
  have hr : 1 ≤ Raise.constant N := one_le_pow₀ (one_le_pow₀ (by norm_num))
  exact mul_le_mul (pow_le_pow_right₀ hr hx)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 hy)) (by positivity)
    (by positivity)

theorem expense_le (G : Graph N V E) (k : ℕ) (hL : 4 ≤ L) (hx : X.card ≤ m)
    (hy : Y.card ≤ m) :
    expense G L X Y k m ≤ overhead N G.β k m L := by
  have hl := Elevate.cutoff_pos hL
  have hb := G.pos
  have hc : 0 ≤ Elevate.cost G.β := by unfold Elevate.cost; positivity
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) hc)
  have hp := Raise.constant_pos N
  refine (mul_le_mul (volumePrice_le N hx hy)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (2 * (m + 1 : ℝ) * L ^ 7) ^ m))
        (pow_pos hl (8 * k)).le) (changePrice_pos G hL Y k m).le (by positivity)).trans_eq ?_
  rw [overhead, factor, pow_add, pow_mul L 7, mul_pow (2 * (m + 1 : ℝ))]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
