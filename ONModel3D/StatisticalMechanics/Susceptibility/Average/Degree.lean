module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Ghost

/-! Local degrees in a fixed angular sector, disorder/charge.md (7).
The tagged first-step identity yields the derivative including zero couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Bridge.Sector

namespace Degree

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Bridge.Graph I E) {q : I → ℝ} {x o : I}

omit [DecidableEq I] in
theorem tagged_symm (q : I → ℝ) (p n : I → ℕ) :
    tagged g q p n = tagged g q n p := by
  rw [tagged_eq, tagged_eq, residual_comm]

/-- An additional opposite pair at a single vertex contributes its squared radius. -/
theorem cancel (hq : 0 ≤ q) (p n : I → ℕ) (x : I) :
    tagged g q (p + Pi.single x 1) (n + Pi.single x 1) = tagged g q p n * q x :=
  (hasSum_term g hq _ _).unique
    (((hasSum_term g hq p n).mul_right (q x)).congr_fun (add_leg g q p n x))

/-- The pairing identity, differentiated with respect to one squared radius.
Use a right derivative at the zero endpoint. -/
theorem tagged_derivative (hq : 0 ≤ q) (p n : I → ℕ) (x : I) :
    HasDerivWithinAt (fun t => tagged g (Function.update q x t) (p + Pi.single x 1) n)
      ((n x : ℝ) * tagged g q p (n - Pi.single x 1) +
        ∑ y, g.jump x y * tagged g q (p + Pi.single y 1) n) (Set.Ici 0) (q x) := by
  have h (p n : I → ℕ) :
      HasDerivAt (fun t => ∫ s in (0:ℝ)..t, tagged g (Function.update q x s) p n)
        (tagged g q p n) (q x) := by
    have hc := (continuous_tagged g p n).comp (continuous_section q x)
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (q x))
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa only [Function.comp_apply, Function.update_eq_self] using hd
  have hh := (h p (n - Pi.single x 1)).const_mul (n x : ℝ)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    (h (p + Pi.single y 1) n).const_mul (g.jump x y)
  have he (t : ℝ) (ht : 0 ≤ t) :=
    tagged_step g (Function.update q x t) (update_nonneg hq x ht) p n x
  simp only [Function.update_self, Function.update_idem] at he
  exact (hh.fun_add hs).hasDerivWithinAt.congr (fun t ht => he t ht) (he _ (hq x))

/-- k equal charges and the corresponding opposite field legs. -/
def mass (x o : I) (k : ℕ) (q : I → ℝ) : ℝ :=
  tagged g q (Pi.single x k) (Pi.single o k)

/-- The first incoming leg has moved to a neighbor. -/
def flow (x o : I) (k : ℕ) (q : I → ℝ) : ℝ :=
  ∑ y, g.jump x y * tagged g q (Pi.single x k + Pi.single y 1) (Pi.single o (k+1))

theorem mass_nonneg (x o : I) (k : ℕ) (q : I → ℝ) : 0 ≤ mass g x o k q :=
  tagged_nonneg _ _ _ _

theorem continuous_mass (x o : I) (k : ℕ) : Continuous (mass g x o k) :=
  continuous_tagged g _ _

theorem mass_derivative (hq : 0 ≤ q) (ho : x ≠ o) (k : ℕ) :
    HasDerivWithinAt (fun t => mass g x o (k+1) (Function.update q x t))
      (flow g x o k q) (Set.Ici 0) (q x) := by
  have h := tagged_derivative g hq (Pi.single x k) (Pi.single o (k+1)) x
  simp only [Pi.single_eq_of_ne ho, Nat.cast_zero, zero_mul, zero_add,
    ← Pi.single_add] at h
  exact h

end Degree

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
