module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Definition
import Mathlib.Tactic

/-! Changing the origin of each free sign permutes the normalized sum.
Its exponential moment then factors into the cosh terms of the wire
action, with a factor one for every unused label. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component

open FixedCenter.Large.Sign (unit)
open Orbit (avg)

variable {N : ℕ+} {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

theorem avg_mul (f : (I → ℤˣ) → ℝ) (δ : I → ℤˣ) :
    avg (fun ε => f (ε * δ)) = avg f := by
  rw [avg,avg]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight δ) f)

theorem avg_cosh (t : I → ℝ) :
    avg (fun ε => Real.exp (∑ k, unit (ε k) * t k)) = ∏ k, Real.cosh (t k) := by
  have he := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset ℤˣ))
    fun k s => Real.exp (unit s * t k)
  rw [Fintype.piFinset_univ] at he
  have hc : (Fintype.card (I → ℤˣ) : ℝ)⁻¹ = ∏ _ : I, (2 : ℝ)⁻¹ := by
    rw [Fintype.card_fun, show Fintype.card ℤˣ = 2 by decide,
      Finset.prod_const,Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  simp only [avg,Real.exp_sum]
  rw [← he,hc,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show (Finset.univ : Finset ℤˣ) = {1,-1} by decide,Finset.sum_pair (by decide),
    Real.cosh_eq]
  simp [unit,div_eq_inv_mul]

theorem avg_exp (a : Fin N) (J : I → T → ℝ) (σ : T → Spin N) (δ : I → ℤˣ) :
    avg (fun ε => Real.exp (∑ k, unit (ε k * δ k) * LeeYang.projection (J k) a σ)) =
      Real.exp (Wire.extra a J σ) := by
  let t := fun k => LeeYang.projection (J k) a σ
  let f := fun ε : I → ℤˣ => Real.exp (∑ k, unit (ε k) * t k)
  refine (avg_mul f δ).trans ((avg_cosh t).trans ?_)
  simp only [t,Wire.extra,Real.exp_sum,Real.exp_log (Real.cosh_pos _)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component
