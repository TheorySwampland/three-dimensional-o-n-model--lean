module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Variation

/-! Mixed derivatives of the actual Gaussian density for an integrable field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

variable {I : Type} [Fintype I] [TopologicalSpace Ω]
    {S : I × Fin 2 → Ω → ℝ} {P : Motion I Ω}

namespace Motion.Regular

theorem log_derivative (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) :
    HasDerivAt (fun t => Real.log (marginal ν (P.move S i b t) y))
      (posterior ν S y (score S P.velocity y i b)) 0 := by
  let c := ((2 * Real.pi) ^ Fintype.card I)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have hp : marginal ν (P.move S i b 0) y ≠ 0 := by
    rw [move_zero]
    exact (marginal_pos ν (fun k => (hS k).measurable) y).ne'
  have h := ((hr.evidence_derivative hS y i b).const_mul c).log hp
  simp only [move_zero, mul_div_mul_left _ _ hc] at h
  exact h

/-- Displacing the second position leaves the first score fixed. -/
theorem second (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ)
    {i j : I} (hij : i ≠ j) (a b : Axis) :
    P.slotDerivative j b (P.slotDerivative i a (fun T => Real.log (marginal ν T y))) S =
      posterior ν S y (score S P.velocity y i a * score S P.velocity y j b) -
        posterior ν S y (score S P.velocity y i a) * posterior ν S y (score S P.velocity y j b) := by
  have he (t : ℝ) : P.slotDerivative i a (fun T => Real.log (marginal ν T y))
      (P.move S j b t) = posterior ν (P.move S j b t) y (score S P.velocity y i a) := by
    rw [slotDerivative, (hr.log_derivative (hr.moved hS j b t) y i a).deriv,
      P.score_other S P.velocity y hij]
  rw [slotDerivative]
  simp only [he]
  exact (hr.posterior_derivative hS y (hr.score_window hS y i a) j b).deriv

theorem third (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ)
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
    rw [hr.second (hr.moved hS k e t) y hij a b,
      P.score_other S P.velocity y hik, P.score_other S P.velocity y hjk]
  have hx : Window ν X := hr.score_window hS y i a
  have hy : Window ν Y := hr.score_window hS y j b
  have hxy := hr.posterior_derivative (X := X * Y) hS y (hx.mul hy) k e
  have h := hxy.fun_sub ((hr.posterior_derivative hS y hx k e).fun_mul
    (hr.posterior_derivative hS y hy k e))
  simp only [move_zero] at h
  rw [slotDerivative]
  simp only [he]
  refine h.deriv.trans ?_
  dsimp only [E, Z]
  ring

theorem reading_eq_mixed (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis), Function.Injective i →
      P.reading ν y n i b S = mixed ν S P.velocity y n i b := by
  rintro (_ | (_ | (_ | (_ | n)))) i b hi
  · rfl
  · rfl
  · exact hr.second hS y (hi.ne (by decide : (0 : Fin 2) ≠ 1)) (b 0) (b 1)
  · exact hr.third hS y (hi.ne (by decide : (0 : Fin 3) ≠ 1))
      (hi.ne (by decide : (0 : Fin 3) ≠ 2)) (hi.ne (by decide : (1 : Fin 3) ≠ 2))
      (b 0) (b 1) (b 2)
  · rfl

end Motion.Regular

/-- Affine displacements require all moments of the individual velocities
and signals, with no bound uniform over samples. -/
theorem reading_affine {V : I → Axis → Fin 2 → Ω → ℝ} (hV : ∀ i b j, Continuous (V i b j))
    (hS : ∀ u, Window ν (S u)) (hv : ∀ i b j, Window ν (V i b j))
    (y : I × Fin 2 → ℝ) {n : ℕ} (i : Fin n → I) (b : Fin n → Axis)
    (hi : Function.Injective i) :
    (Motion.affine V hV).reading ν y n i b S = mixed ν S V y n i b :=
  (Motion.Regular.affine hV hv).reading_eq_mixed hS y n i b hi

theorem meanMixed_eq_reading {V : I → Axis → Fin 2 → Ω → ℝ} (hV : ∀ i b j, Continuous (V i b j))
    (hS : ∀ u, Window ν (S u)) (hv : ∀ i b j, Window ν (V i b j))
    {n : ℕ} (i : Fin n → I) (b : Fin n → Axis) (hi : Function.Injective i)
    (x : I × Fin 2 → ℝ) :
    meanMixed ν S V n i b x =
      ∫ ξ, (Motion.affine V hV).reading ν (x + ξ) n i b S ∂Mesh.Grid.noise I := by
  exact integral_congr_ae (.of_forall fun _ => (reading_affine hV hS hv _ i b hi).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
