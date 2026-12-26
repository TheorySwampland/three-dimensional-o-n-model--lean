module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Ghost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
import Mathlib.Tactic

/-! Condition on the squared longitudinal amplitudes of a circle model.
The longitudinal one- and two-point functions are precisely the moments
of a sign model with a common ghost vertex. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (monomial monomial_add)
open scoped unitInterval

structure Rotor (V E : Type) where
  u : E → V
  v : E → V
  A : E → ℝ
  g : V → ℝ
  bond : ∀ e, 0 ≤ A e
  field : ∀ i, 0 ≤ g i

namespace Rotor

variable {V E : Type} (S : Rotor V E)

def network : Graph V E := Large.Plane.graph S.u S.v S.bond S.field

def model (w : V → I) : Model V (Option V) (E ⊕ V) where
  graph := ghost S.u S.v (strength_nonneg S.u S.v S.bond S.field w)
  site := some
  ghost := none
  amp := radius w
  nonneg := radius_nonneg w
  bound i := Real.sqrt_le_one.mpr (w i).property.2

variable [Fintype V] [Fintype E]

def action := Large.Plane.rotorAction S.u S.v S.A S.g

theorem continuous_action : Continuous S.action :=
  Large.Plane.continuous_rotorAction _ _ _ _

def atAmp (F : (V → Coords) → ℝ) : (V → I) → ℝ :=
  S.network.conditional splitTwo.P splitTwo.Q F

def P (i : V) := S.atAmp (spin i)

def Q (i k : V) := S.atAmp (left i k)

theorem continuous_atAmp {F : (V → Coords) → ℝ} (hF : Continuous F) :
    Continuous (S.atAmp F) := S.network.continuous_conditional _ _ hF

theorem Q_eq (i k : V) (w : V → I) : S.Q i k w =
    radius w i * radius w k *
      average splitTwo.P.μ splitTwo.P.dir S.u S.v S.A S.g (edge splitTwo.P.dir i k) w := by
  have he := S.network.conditional_left splitTwo.P splitTwo.Q w (H := left i k)
    (r := 0) (t := radius w i * radius w k) (.edge i k)
    (fun a b => by rw [left_sample, zero_add])
  rw [zero_add] at he
  exact he

theorem monotone_P (i : V) : Monotone (S.P i) := S.network.monotone_spin _ _ _

theorem monotone_Q (i k : V) : Monotone (S.Q i k) := by
  have h := splitTwo.P.good S.u S.v S.bond S.field
  rw [show S.Q i k = _ from funext (S.Q_eq i k)]
  exact monotone_word i k (h.mono (.edge i k)) (h.mem (.edge i k))

variable [DecidableEq V] [DecidableEq E]

theorem model_P (i : V) (w : V → I) : (S.model w).p i = S.P i w := by
  rw [P, atAmp, Graph.conditional_spin, Model.p]
  have hf : face signDir i = monomial (Pi.single i 1) :=
    funext fun z => (sign_single i z).symm
  change radius w i * two (ghost S.u S.v (strength_nonneg S.u S.v S.bond S.field w))
    (some i) none = radius w i * average
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) signDir S.u S.v S.A S.g (face signDir i) w
  rw [hf, average_signDir, ghost_one]
  rfl

theorem model_Q (i k : V) (w : V → I) : (S.model w).q i k = S.Q i k w := by
  rw [Q_eq, Model.q]
  have hf : edge signDir i k = monomial (Pi.single i 1 + Pi.single k 1) := by
    funext z
    simp only [edge, pair, signDir, zero_mul, add_zero, monomial_add, sign_single]
  change radius w i * radius w k * two
    (ghost S.u S.v (strength_nonneg S.u S.v S.bond S.field w)) (some i) (some k) =
      radius w i * radius w k * average
        (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) signDir S.u S.v S.A S.g (edge signDir i k) w
  rw [hf, average_signDir, ghost_two]
  rfl

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
