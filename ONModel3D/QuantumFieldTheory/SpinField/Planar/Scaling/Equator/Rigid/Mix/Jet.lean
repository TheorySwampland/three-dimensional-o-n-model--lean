module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Weight
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! The two affine errors in the real Gram matrix of the four
windows. Only the norm of the unperturbed vector at the center is
exact. After mixing there is one linear drift and a quadratic error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Set Half
open scoped ComplexConjugate

abbrev Index := Fin 4 × Fin 4

def size (x : Fin 4 → ℂ) : ℝ := ∑ i, ‖x i‖^2

def product (x : Fin 4 → ℂ) (k : Index) := (x k.1).re * (x k.2).re

structure Jet (ε : ℝ) where
  value : Index → ℝ
  tangent : Index → ℝ
  zero : value (0, 0) = 0
  small : ∀ k, |value k| ≤ ε
  slope : ∀ k, |tangent k| ≤ ε

variable {ε : ℝ}

def Jet.error (J : Jet ε) (u : ℝ) (x : Fin 4 → ℂ) :=
  ∑ k, (J.value k + u * J.tangent k) * product x k

namespace Param
variable (a : Param)

def pair (k : Index) (u : ℝ) := product (a.scalar u) k

def drift (J : Jet ε) :=
  ∑ k, (J.value k * deriv (a.pair k) 0 + J.tangent k * a.pair k 0)

def correction (J : Jet ε) (k : Index) (u : ℝ) :=
  J.value k * remainder (a.pair k) u +
    J.tangent k * (deriv (a.pair k) 0 + u * remainder (a.pair k) u)

theorem pair_smooth (k : Index) : ContDiff ℝ 2 (a.pair k) := by
  have hc (i) : ContDiff ℝ 2 (fun u : ℝ => (a.scalar u i).re) :=
    Complex.reCLM.contDiff.comp (((a.diff i).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)
  exact (hc k.1).mul (hc k.2)

theorem center_pair (J : Jet ε) (k : Index) : J.value k * a.pair k 0 = 0 := by
  have he (i : Fin 4) : a.scalar 0 i = if i = 0 then 1 else 0 := by
    rw [a.scalar_zero]
    fin_cases i <;> simp
  rcases k with ⟨i, j⟩
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [hi, hj, J.zero]
    simp [pair, product, he, hj]
  simp [pair, product, he, hi]

theorem error_eq (J : Jet ε) (u : ℝ) :
    J.error u (a.scalar u) =
      a.drift J * u + (∑ k, a.correction J k u) * u^2 := by
  rw [Jet.error, drift, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (J.value k + u * J.tangent k) * a.pair k u = _
  have he := remainder_eq (a.pair k) u
  unfold correction
  linear_combination a.center_pair J k - (J.value k + u * J.tangent k) * he

end Param
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
