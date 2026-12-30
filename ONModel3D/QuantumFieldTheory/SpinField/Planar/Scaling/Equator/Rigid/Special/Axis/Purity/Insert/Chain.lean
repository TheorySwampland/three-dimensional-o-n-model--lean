module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Play
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The powers of the square of an operator between two planes read a function
of the first plane by a chain. The chain alternates between the reading of
the adjoint, at height b in its interval, and the reading at height a. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper level level_subset_upper)
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe project_inner project_test readLp_ae
  bounded_memLp)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open scoped ComplexInnerProductSpace ComplexConjugate

/-- The reading of the chain with index i. -/
def piece {A : Type*} (P Q : A) (i : ℕ) : A := if Even i then P else Q

/-- The height of the reading with index i. -/
def place (a b i : ℕ) : ℕ := i*(a+b) + if Even i then b else a

def word (P Q : Config → ℂ) (a b k : ℕ) (σ : Config) : ℂ :=
  ∏ i ∈ Finset.range (2*k), piece P Q i (shift (lift (place a b i)) σ)

variable {P Q : Config → ℂ} {a b : ℕ}

theorem word_succ (k : ℕ) (σ : Config) :
    word P Q a b (k+1) σ = (P (shift (lift b) σ) * Q (shift (lift a) (shift (lift (b+a)) σ))) *
      word P Q a b k (shift (lift (b+a+(a+b))) σ) := by
  have h₂ (i : ℕ) : piece P Q (i+2) = piece P Q i := by
    simp only [piece,Nat.even_add,even_two,iff_true]
  have h₃ (i : ℕ) : place a b (i+2) = b+a+(a+b)+place a b i := by
    simp only [place,Nat.even_add,even_two,iff_true]
    ring
  have h₀ : piece P Q 0 = P := by simp [piece]
  have h₁ : piece P Q 1 = Q := by simp [piece]
  have p₀ : place a b 0 = b := by simp [place]
  have p₁ : place a b 1 = b+a+a := by simp [place]; ring
  simp only [word,shift_lift]
  rw [show 2*(k+1) = 2*k+1+1 by ring,Finset.prod_range_succ',Finset.prod_range_succ']
  simp only [zero_add,add_assoc,Nat.reduceAdd,h₀,h₁,p₀,p₁,h₂,h₃]
  ring

variable {ν : ProbabilityMeasure Config} {S S' : Whole ν →L[ℂ] Whole ν}

theorem plays_power (h' : Plays S' (b+a) fun σ => P (shift (lift b) σ))
    (h : Plays S (a+b) fun σ => Q (shift (lift a) σ)) (k : ℕ) :
    Plays ((S' * S)^k) (2*k*(a+b)) (word P Q a b k) := by
  induction k with
  | zero =>
    rw [pow_zero,mul_zero,zero_mul]
    exact Plays.one.congr (funext fun σ => by
      simp only [word,mul_zero,Finset.range_zero,Finset.prod_empty])
  | succ k ih =>
    rw [pow_succ',show 2*(k+1)*(a+b) = (b+a+(a+b)) + 2*k*(a+b) by ring]
    exact ((h'.mul h).mul ih).congr (funext fun σ => (word_succ k σ).symm)

/-- Matrix elements between two copies of one function of the first plane. -/
theorem power_inner (h' : Plays S' (b+a) fun σ => P (shift (lift b) σ))
    (h : Plays S (a+b) fun σ => Q (shift (lift a) σ)) {V : Config → ℂ}
    (hV : Measurable[observed 2 (level 0 0)] V) (hm : Measurable V) (bV : Bounded V) (k : ℕ) :
    ⟪observe ν V hm bV,((S' * S)^k) (observe ν V hm bV)⟫ =
      ∫ σ, conj (V σ) * (word P Q a b k σ * V (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure := by
  have hV' : Measurable[observed 2 (upper 0 0)] V :=
    hV.mono (observed_mono (level_subset_upper 0 0)) le_rfl
  have hp := plays_power h' h k
  have hl := (hp.later hV').mono (observed_le 2 _) le_rfl
  rw [hp.act V hV' hm bV hl (hp.later_bounded bV)]
  refine (project_inner ν _ _).trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(show ⇑(observe ν V hm bV).val =ᵐ[ν.toMeasure] V from
      (Lp.ext_iff.mp (project_test ν V hV bV)).trans (readLp_ae ν V hV bV)),
    (bounded_memLp ν hl (hp.later_bounded bV)).coeFn_toLp] with σ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
