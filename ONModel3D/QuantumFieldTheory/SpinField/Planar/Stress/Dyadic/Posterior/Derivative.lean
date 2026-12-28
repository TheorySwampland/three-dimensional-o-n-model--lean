module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Variation

/-! Second and third derivatives of the actual Gaussian marginal at distinct positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter

variable {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I]

variable (ν : ProbabilityMeasure Ω) {S : I × Fin 2 → Ω → ℝ}

/-- Gaussian density with two independent real channels at each position. -/
def marginal (S : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) : ℝ :=
  ((2 * Real.pi) ^ Fintype.card I)⁻¹ * ∫ ω, likelihood S y ω ∂ν.toMeasure

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem marginal_pos (hS : ∀ k, Measurable (S k)) (y : I × Fin 2 → ℝ) :
    0 < marginal ν S y :=
  mul_pos (by positivity) (evidence_pos ν hS y)

namespace Motion

variable (P : Motion I Ω)

/-- Vary one window at a time, holding all output values fixed. -/
def slotDerivative (i : I) (b : Axis) (F : (I × Fin 2 → Ω → ℝ) → ℝ)
    (S : I × Fin 2 → Ω → ℝ) : ℝ :=
  deriv (fun t => F (P.move S i b t)) 0

theorem log_derivative (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) :
    HasDerivAt (fun t => Real.log (marginal ν (P.move S i b t) y))
      (posterior ν S y (score S P.velocity y i b)) 0 := by
  let c := ((2 * Real.pi) ^ Fintype.card I)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have hp : marginal ν (P.move S i b 0) y ≠ 0 := by
    rw [move_zero]
    exact (marginal_pos ν (fun k => (hS k).measurable) y).ne'
  have h := ((P.evidence_derivative ν hS y i b).const_mul c).log hp
  simp only [move_zero, mul_div_mul_left _ _ hc] at h
  exact h

/-- Differentiate the score from the first position at a second
position, where the first score is constant in the prior variable. -/
theorem second (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    {i j : I} (hij : i ≠ j) (a b : Axis) :
    P.slotDerivative j b (P.slotDerivative i a (fun T => Real.log (marginal ν T y))) S =
      posterior ν S y (score S P.velocity y i a * score S P.velocity y j b) -
        posterior ν S y (score S P.velocity y i a) * posterior ν S y (score S P.velocity y j b) := by
  have he (t : ℝ) : P.slotDerivative i a (fun T => Real.log (marginal ν T y))
      (P.move S j b t) = posterior ν (P.move S j b t) y (score S P.velocity y i a) := by
    rw [slotDerivative, (P.log_derivative ν (P.continuous_move_at hS j b t) y i a).deriv,
      P.score_other S P.velocity y hij]
  rw [slotDerivative]
  simp only [he]
  exact (P.posterior_derivative ν hS y (P.continuous_score hS y i a) j b).deriv

theorem third (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b e : Axis) :
    let E := posterior ν S y
    let X := score S P.velocity y i a
    let Y := score S P.velocity y j b
    let Z := score S P.velocity y k e
    P.slotDerivative k e
      (P.slotDerivative j b (P.slotDerivative i a (fun T => Real.log (marginal ν T y)))) S =
      E (X * Y * Z) - E (X * Y) * E Z - E (X * Z) * E Y - E (Y * Z) * E X +
        2 * E X * E Y * E Z := by
  intro E X Y Z
  have he (t : ℝ) : P.slotDerivative j b
      (P.slotDerivative i a (fun T => Real.log (marginal ν T y))) (P.move S k e t) =
      posterior ν (P.move S k e t) y (X * Y) -
        posterior ν (P.move S k e t) y X * posterior ν (P.move S k e t) y Y := by
    rw [P.second ν (P.continuous_move_at hS k e t) y hij a b,
      P.score_other S P.velocity y hik, P.score_other S P.velocity y hjk]
  have hx : Continuous X := P.continuous_score hS y i a
  have hy : Continuous Y := P.continuous_score hS y j b
  have hxy := P.posterior_derivative ν hS y (hx.mul hy) k e
  have h := hxy.fun_sub ((P.posterior_derivative ν hS y hx k e).fun_mul
    (P.posterior_derivative ν hS y hy k e))
  simp only [move_zero] at h
  rw [slotDerivative]
  simp only [he]
  refine h.deriv.trans ?_
  dsimp only [E, Z]
  ring

/-- The mixed location derivative of the table log density for the affine
strain. Degrees other than two and three have zero chain coefficient. -/
def reading (y : I × Fin 2 → ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis)
    (S : I × Fin 2 → Ω → ℝ) : ℝ :=
  let F := fun T => Real.log (marginal ν T y)
  match n, i, b with
  | 2, i, b =>
    P.slotDerivative (i 1) (b 1) (P.slotDerivative (i 0) (b 0) F) S
  | 3, i, b =>
    P.slotDerivative (i 2) (b 2)
      (P.slotDerivative (i 1) (b 1) (P.slotDerivative (i 0) (b 0) F)) S
  | _, _, _ => 0

theorem reading_eq_mixed (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis), Function.Injective i →
      P.reading ν y n i b S = mixed ν S P.velocity y n i b := by
  rintro (_ | (_ | (_ | (_ | n)))) i b hi
  · rfl
  · rfl
  · exact P.second ν hS y (hi.ne (by decide : (0 : Fin 2) ≠ 1)) (b 0) (b 1)
  · exact P.third ν hS y (hi.ne (by decide : (0 : Fin 3) ≠ 1))
      (hi.ne (by decide : (0 : Fin 3) ≠ 2)) (hi.ne (by decide : (1 : Fin 3) ≠ 2))
      (b 0) (b 1) (b 2)
  · rfl

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
