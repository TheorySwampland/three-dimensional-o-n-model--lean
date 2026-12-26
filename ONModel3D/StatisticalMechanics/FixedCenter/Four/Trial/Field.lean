module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Coin

/-! Truncation of the estimator at a given coordinate of a causal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

/-- Test fields chosen causally by the triangular approximation. -/
structure Field (V : Test T C R m) where
  w : Tape T R → Index T R m → Sample T C → ℝ
  w' : Tape T R → Index T R m → Sample T C → ℝ
  w'' : Tape T R → Index T R m → Sample T C → ℝ
  adm : ∀ ω, Admissible (V.scheme ω) (w ω) (w' ω) (w'' ω)
  causal : ∀ ω ω' d, (∀ j ≤ d, (V.scheme ω).act j = (V.scheme ω').act j) →
    w ω d = w ω' d ∧ w' ω d = w' ω' d

namespace Field

variable (B : Field V) (D : Data (Vertex T) C) (ω : Tape T R) (d : Index T R m)

def term := D.flux ((V.scheme ω).coord d) (B.w ω d) (B.w' ω d)

def energyAt := D.cost ((V.scheme ω).coord d) (B.w ω d) (B.w' ω d)

def gross := ∫ z, V.guess ω z * B.term D ω d z ∂D.law

def current := ∫ z, V.visible ω d z * B.term D ω d z ∂D.law

def power := ∫ z, B.energyAt D ω d z ∂D.law

variable {D}

theorem tame_term (hD : D.Valid) : Tame (B.term D ω d) :=
  hD.tame_flux ((B.adm ω).smooth d).tame ((B.adm ω).smooth d).tame'

theorem tame_energyAt (hD : D.Valid) : Tame (B.energyAt D ω d) :=
  hD.tame_cost ((B.adm ω).smooth d).tame ((B.adm ω).smooth d).tame'

theorem power_nonneg (hD : D.Valid) : 0 ≤ B.power D ω d :=
  integral_nonneg fun z => add_nonneg (mul_nonneg (hD.two_nonneg _ _ z) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (hD.field_nonneg _) (hD.mag_nonneg _ z)) (sq_nonneg _))

theorem sum_visible (hV : V.Valid) (D : Data (Vertex T) C) (z : Sample T C) :
    ∑ ω, pathMass V.plan.p ω * (V.guess ω z * B.term D ω d z) =
      ∑ ω, pathMass V.plan.p ω * (V.visible ω d z * B.term D ω d z) := by
  simp only [Test.guess, Test.visible, add_mul, mul_add, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (γ := Tape T R)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : start i 0 ≤ d
  · simp [hi]
  · simp only [ite_eq_right hi,zero_mul,mul_zero,Finset.sum_const_zero]
    refine hV.sum_delta i z (fun ω => B.term D ω d z) ?_
    intro ω
    have he := B.causal (Scan.flip V.plan i ω) ω d fun j hj =>
      hV.earlier_act ω (hj.trans_lt (lt_of_not_ge hi))
    simp only [term,he.1,he.2,Test.scheme]

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
