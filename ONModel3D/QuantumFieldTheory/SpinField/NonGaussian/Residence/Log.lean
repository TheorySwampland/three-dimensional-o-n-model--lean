module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic

/-! From a square-sum estimate with a logarithmic loss in the physical
radius to the axial bound used in the outer scale selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]

/-- The squared axial reading multiplied by the dyadic volume. -/
def axialSquare (P : Site → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(3*n) * P (Pi.single 0 (↑(2^n : ℕ) : ℤ)) ^ 2

theorem logb_succ_bound {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, Real.logb 2 ((n:ℝ) + 1) ≤ ε * n + B := by
  let a := (2:ℝ)^ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) he
  let C := 1 + (a - 1)⁻¹
  have ht := sub_pos.mpr ha
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Real.logb 2 C, fun n => ?_⟩
  have h : (n:ℝ) + 1 ≤ C * a^n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (by linarith : -1 ≤ a) n) hC.le)
    dsimp only [C]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (a - 1))]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  have hpos := zero_lt_one.trans ha
  rw [Real.logb_mul hC.ne' (by positivity), Real.logb_pow, show Real.logb 2 a = ε from
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

/-- The positive visit hypothesis is needed before taking its real
logarithm. No regularity or lower growth assumption on the mass enters. -/
theorem visitBound_of_square (hν : IsFreeBoundaryState β ν)
    (hp : ∀ x, 0 < P x)
    {A : ℝ} (hA : 0 < A)
    (h : ∀ n : ℕ, axialSquare P n ≤ A * ((n:ℝ)+1)^2 * Charge.mass ν (2^n))
    (hY : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      Real.logb 2 (Charge.mass ν (2^n)) ≤ ε * n + C) :
    ArmLoss.VisitBound (ArmLoss.pointLog P) := by
  intro ε he
  obtain ⟨C,hC⟩ := hY ε he
  obtain ⟨B,hB⟩ := logb_succ_bound (half_pos he)
  refine ⟨(Real.logb 2 A + 2*B + C)/2, fun n => ?_⟩
  have hp' := hp (Pi.single 0 (↑(2^n : ℕ) : ℤ))
  have hx : 0 < axialSquare P n := mul_pos (by positivity) (sq_pos_of_pos hp')
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx (h n)
  rw [axialSquare, Real.logb_mul (by positivity) (by positivity), Budget.logb_two_pow,
    Real.logb_pow, Real.logb_mul (by positivity) (Charge.mass_pos hν _).ne',
    Real.logb_mul hA.ne' (by positivity), Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat] at hlog
  unfold ArmLoss.pointLog
  linarith only [hlog,hB n,hC n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
