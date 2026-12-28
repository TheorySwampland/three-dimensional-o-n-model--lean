module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.One
import Mathlib.Tactic

/-! An explicit visible derivative without division by a vanishing hidden coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}


def cross (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  2 * (bit i ε * rest i σ ε) / Fintype.card T

def reduced (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  sample σ ε - axis σ i * cross i σ ε

def raw (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  bit i ε * source β p h i σ ε

def direct (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) (σ : T → Spin N)
    (ε : T → ℤˣ) :=
  2 * (along c σ - (σ i).val c * (1 + response β p h i σ ε * rest i σ ε)) /
    Fintype.card T

def f (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (σ : T → Spin N) (i : T) : ℝ :=
  mean (action β p h) σ (direct β p h c i σ) - (σ i).val c *
    (cov (action β p h) σ (reduced i σ) (weight β p h i σ) +
      cov (action β p h) σ (cross i σ) (raw β p h i σ))

def derivative (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (σ : T → Spin N) (i : T) :=
  mean (action β p h) σ (drift c i σ) +
    cov (action β p h) σ (sample σ) (score β p h c i σ)

omit [DecidableEq T] in
theorem reduced_eq (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    reduced i σ ε = ((rest i σ ε)^2 + (axis σ i)^2) / Fintype.card T + visible σ := by
  have ht : total σ ε = rest i σ ε + bit i ε * axis σ i := by
    rw [rest, val, sub_add_cancel]
  rw [reduced, sample_eq, ht, cross, add_sq, mul_pow, bit_sq]
  ring

theorem change_reduced (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    reduced i σ (changeAt i ε) = reduced i σ ε := by rw [reduced_eq, change_rest, reduced_eq]

theorem mean_drift (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) (σ : T → Spin N) :
    mean (action β p h) σ (drift c i σ) =
      axis σ i * mean (action β p h) σ (direct β p h c i σ) := by
  have he (ε : T → ℤˣ) : bit i ε * total σ ε = axis σ i + bit i ε * rest i σ ε := by
    rw [rest, val, mul_sub, ← mul_assoc, ← sq, bit_sq]
    ring
  unfold drift direct
  simp only [he, mean_div, mean_mul, mean_sub, mean_add, mean_const]
  rw [mean_bit β p h i σ (change_rest i σ)]
  ring

theorem cov_raw (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) :
    cov (action β p h) σ (sample σ) (raw β p h i σ) =
      axis σ i * (cov (action β p h) σ (reduced i σ) (weight β p h i σ) +
        cov (action β p h) σ (cross i σ) (raw β p h i σ)) := by
  have he : sample σ = fun ε => reduced i σ ε + axis σ i * cross i σ ε :=
    funext fun ε => by rw [reduced, sub_add_cancel]
  rw [he, cov_add, cov_mul, mul_add]
  exact congrArg (· + _) (cov_bit β p h i σ (change_reduced i σ))

theorem derivative_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (σ : T → Spin N) (i : T) :
    derivative β p h c σ i = axis σ i * f β p h c σ i := by
  have he : score β p h c i σ = fun ε => -(σ i).val c * raw β p h i σ ε := rfl
  rw [derivative, mean_drift, he, cov_comm, cov_mul, cov_comm, cov_raw, f]
  ring

theorem load_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (σ : T → Spin N) (i : T) :
    Blocks.load β p h (f β p h c) σ i =
      mean (action β p h) σ (bit i) * derivative β p h c σ i := by
  rw [Blocks.load, ← Sign.expectation_axis, expectation_eq, derivative_eq, ← mul_assoc]
  refine congrArg (· * _) ?_
  exact mean_right (action β p h) σ (bit i) (axis σ i)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
