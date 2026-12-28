module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Point
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Signed

/-! Represent the hidden scalar signs in the periodic edge wiring with exactly the same Boltzmann weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open Stiffness.Frozen (union prob prob_mono spot Allowed graph_le)
variable [Fintype T] [DecidableEq T]

open Stiffness.Frozen (extra extra_mem success success_le signAt)
variable {a g : T → ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open FixedCenter.Large.Radial (toUnit unit_toUnit)
open FixedCenter.Large.Wick (signed energy)
open Stiffness.Mark (signMean signSum mass)

def encode (T : Type) : (T → Bool) ≃ (T → ℤˣ) := Equiv.piCongrRight fun _ => toUnit

omit [Fintype T] [DecidableEq T] [AddCommGroup T] in
theorem encode_sign (b : T → Bool) (i : T) :
    ((encode T b i : ℤ) : ℝ) = sign (b i) := unit_toUnit _

def exponent (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (b : T → Bool) :=
  energy (High.J β p) (signed (encode T b) a) + ∑ i, g i * signed (encode T b) a i

theorem exponential (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (b : T → Bool) :
    boltzmann Finset.univ (wire p).term (strength β p a g) b =
      Real.exp (exponent β p a g b) := by
  rw [boltzmann, exponent, energy, High.J_pair β p (fun _ _ => mul_comm _ _),
    Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine congrArg Real.exp (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Wiring.monomial_term]
    simp only [strength, wire, Sum.elim_inl, signAt, Option.elim_some, signed, encode_sign]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Wiring.monomial_term]
    simp only [strength, wire, Sum.elim_inr, signAt, Option.elim_some, Option.elim_none,
      signed, encode_sign]
    ring

theorem chance (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (b : T → Bool) :
    (wire p).chance (strength β p a g) b =
      Real.exp (exponent β p a g b) / ∑ w, Real.exp (exponent β p a g w) := by
  simp only [Wiring.chance, numerator, exponential, monomial_zero, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
