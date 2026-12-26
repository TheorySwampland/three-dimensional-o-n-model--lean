module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quartic

/-! Mixed fourth harmonics of two orthogonal planes, centerstep/axis.md (4).
A combination of four coordinate-plane harmonics gives the product of two
real quadratic differences. Turning each plane by an eighth turn gives the
product of the imaginary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Filter PhaseDiagram
open LeeYang (mean)
open QuantumFieldTheory.SpinField.Critical.AngularCharge (planeRotation_other)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {a b c d i : Fin N}

def mixed (a b c d : Fin N) (s : Spin N) : ℝ :=
  (coord a b s ^ 2 * conj (coord c d s ^ 2)).re

theorem mixed_eq (a b c d : Fin N) (s : Spin N) :
    mixed a b c d s = second a b s * second c d s + imaginary a b s * imaginary c d s := by
  simp [mixed, coord, second, imaginary, sq]
  ring

theorem eighth_other (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (s : Spin N) :
    (rotateSpin (eighth hab) s).val i = s.val i :=
  planeRotation_other hab _ _ hia hib

theorem mixed_unit (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ε : ℝ} (hε : |ε| = 1) : Upper β power (fun s => ε * mixed a b c d s) := by
  have hn : |-ε| = 1 := (abs_neg ε).trans hε
  have hr : Upper β power (fun s => ε * (second a b s * second c d s)) := by
    have h₁ := (fourth_unit hN hβ hp hab had hε).add (fourth_unit hN hβ hp hab hbc hε)
    have h₂ := (fourth_unit hN hβ hp hab hac hn).add (fourth_unit hN hβ hp hab hbd hn)
    refine ((h₁.add h₂).scale (by norm_num : (0 : ℝ) < 1 / 6)).congr fun s => ?_
    simp only [fourth_eq, second]
    ring
  have hi : Upper β power (fun s => ε * (imaginary a b s * imaginary c d s)) := by
    refine ((hr.rotate (eighth hcd)).rotate (eighth hab)).congr fun s => ?_
    have he (t : Spin N) : second a b (rotateSpin (eighth hcd) t) = second a b t := by
      rw [second, eighth_other hcd hac had, eighth_other hcd hbc hbd]
      rfl
    rw [he, second_eighth, second_eighth]
    simp only [imaginary, eighth_other hab hac.symm hbc.symm, eighth_other hab had.symm hbd.symm]
  exact (hr.add hi).congr fun s => by rw [mixed_eq, mul_add]

/-- The bound holds for the mixed harmonic after any common orthogonal
transformation, with the same exponent as for a single fourth harmonic. -/
theorem mixed_pressure (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
          Real.exp (s * ∑ x, mixed a b c d (rotateSpin U (σ x))))) ≤
            C * |s| ^ (4 * r / (2 + r)) * Fintype.card (DyadicTorus k) := by
  have hp' := mixed_unit hN hβ hp hab hac had hbc hbd hcd (ε := 1) abs_one
  have hn' := mixed_unit hN hβ hp hab hac had hbc hbd hcd (ε := -1) (by simp)
  simp only [one_mul, neg_one_mul] at hp' hn'
  exact hp'.uniform hn'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
