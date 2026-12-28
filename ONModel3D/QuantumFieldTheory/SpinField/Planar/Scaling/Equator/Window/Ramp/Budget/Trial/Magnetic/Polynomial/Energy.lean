module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Reading
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Coefficient energy for the signed observation polynomial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

def energy (A : Finset Tag) (c : ℝ) (w : Finset Tag → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, c ^ S.card * (w S) ^ 2

theorem energy_insert {A : Finset Tag} {j : Tag} (hj : j ∉ A) (c : ℝ)
    (w : Finset Tag → ℝ) :
    energy (insert j A) c w = energy A c w + c * energy A c (fun S => w (insert j S)) := by
  simp only [energy,sum_powerset_insert hj,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun S hS => ?_)
  have hs := mem_powerset.mp hS
  rw [card_insert_of_notMem (fun h => hj (hs h)),pow_succ',mul_assoc]

/-- One coefficient for every set of distinct windows and every
choice of a real coordinate in each window. -/
def Dominates (μ : Channel.State) (A : Finset Tag) (f : Channel.Field → ℝ) (a : ℝ)
    (w : Finset Tag → ℝ) : Prop :=
  ∀ S ⊆ A, ∀ i : Tag → Fin 2,
    |(∫ σ, f σ * ∏ j ∈ S, leg j (i j) σ ∂μ.toMeasure) - if S = ∅ then a else 0| ≤ w S

variable {μ : Channel.State} {A : Finset Tag} {j : Tag} {f : Channel.Field → ℝ}
    {a : ℝ} {w : Finset Tag → ℝ}

theorem Dominates.restrict (h : Dominates μ (insert j A) f a w) :
    Dominates μ A f a w :=
  fun S hS => h S (hS.trans (subset_insert _ _))

theorem Dominates.mark (h : Dominates μ (insert j A) f a w) (hj : j ∉ A)
    (b : Fin 2) :
    Dominates μ A (fun σ => f σ * leg j b σ) 0 (fun S => w (insert j S)) := by
  intro S hS i
  have hs : j ∉ S := fun hj' => hj (hS hj')
  have hp (σ : Channel.Field) :
      f σ * (∏ k ∈ insert j S, leg k (Function.update i j b k) σ) =
        f σ * leg j b σ * ∏ k ∈ S, leg k (i k) σ := by
    rw [prod_insert hs,Function.update_self,← mul_assoc]
    exact congrArg (_ * ·) (prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (show k ≠ j from fun e => hs (e ▸ hk))])
  have hh := h (insert j S) (insert_subset_insert j hS) (Function.update i j b)
  simpa only [hp,(insert_nonempty j S).ne_empty,ite_false,ite_self] using hh

theorem polynomial_power (hf : Continuous f) (h : Dominates μ A f a w) (r : ℕ) :
    Power r (fun y => polynomial μ A f a y ^ 2) (energy A (2 * price r) w) := by
  induction A using Finset.induction_on generalizing f a w with
  | empty =>
    have hb := h ∅ (Subset.refl _) (fun _ => 0)
    simp only [prod_empty,mul_one,ite_true] at hb
    simp only [polynomial,product,prod_empty,mul_one,energy,powerset_empty,sum_singleton,
      card_empty,pow_zero,one_mul]
    exact (Power.const r (sq_nonneg _)).mono
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2)
  | @insert j A hj ih =>
    have h₀ := ih hf h.restrict
    have h₁ := ih (hf.mul (continuous_leg j 0)) (h.mark hj 0)
    have h₂ := ih (hf.mul (continuous_leg j 1)) (h.mark hj 1)
    refine (fresh (measurable_polynomial μ _ hf a)
      (polynomial_update μ hj hf a) h₀ h₁ h₂).mono ?_
    rw [energy_insert hj]
    exact le_of_eq (by ring)

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
