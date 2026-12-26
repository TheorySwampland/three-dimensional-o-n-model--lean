module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Lower
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
import Mathlib.Tactic

/-! Pass back to the normalized law on spins. The conditional drift is
centred, and its second moment controls the sum of the visible costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory LeeYang
open Projection (Poly ev visible outside mem_outside ev_mul ev_C evC evC_apply lift norm_lift_sq)
open FixedCenter.Large.Sign (Blind totalL integral_mul_average blind_condition averageC average)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (action continuous_action integral_action_eq
  interaction interaction_symm interaction_nonneg)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h : ℝ} {p : Site →+ T} {ψ : Poly T N}

theorem law_integral (β : ℝ) (p : Site →+ T) (h : ℝ) (F : (T → Spin N) → ℝ) :
    (∫ σ, F σ ∂law N β p h) =
      (∫ σ, F σ * Real.exp (ev (full N β p h) σ) ∂prior T N) / partition (action (N := N) β p h) := by
  simp only [law, integral_action_eq, LeeYang.mean, ev_full]

theorem law_blind (β : ℝ) (p : Site →+ T) (h : ℝ)
    {G : C(T → Spin N, ℝ)} (hG : Blind 0 G) :
    (∫ σ, G σ ∂law N β p h) =
      totalL (potential N β p) (G * localMass N β p h) / partition (action (N := N) β p h) := by
  let S := full N β p h
  rw [law_integral]
  refine congrArg (· / _) ?_
  refine (integral_mul_average hG G.continuous (Projection.weight S).continuous).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change G σ * averageC 0 (Projection.weight S) σ =
    G σ * localMass N β p h σ * Real.exp (ev (potential N β p) σ)
  rw [mul_assoc]
  exact congrArg (G σ * ·) (average_action (A := interaction β p) (c := fun _ => h)
    (visible_potential N β p) σ)

theorem law_centered (β : ℝ) (p : Site →+ T) (h : ℝ) (ψ : Poly T N) :
    (∫ σ, fluxC 0 (full N β p h) ψ σ ∂law N β p h) = 0 := by
  rw [law_integral, fluxC_centered, zero_div]

theorem law_le (hβ : 0 ≤ β) (hh : 0 ≤ h) (p : Site →+ T) (hψ : ψ ∈ visible T 0 0) :
    (∑ k ∈ outside (0:Fin N) 0, ∫ σ, cost β p h ψ k σ ∂law N β p h) ≤
      ∫ σ, fluxC 0 (full N β p h) ψ σ ^ 2 ∂law N β p h := by
  let S := full N β p h
  have hb : Blind 0 (fluxC 0 S ψ ^ 2 : C(T → Spin N, ℝ)) :=
    fun ε σ => congrArg (· ^ 2) (blind_condition (a := 0) S (evC (drift 0 S ψ)) ε σ)
  rw [← integral_finsetSum _ fun k _ => (continuous_cost β p h ψ k).integrable_of_hasCompactSupport (.of_compactSpace _)]
  change (∫ σ, fees β p h ψ σ ∂law N β p h) ≤ ∫ σ, (fluxC 0 S ψ ^ 2) σ ∂law N β p h
  rw [law_blind β p h (blind_fees β p h hψ), law_blind β p h hb]
  exact div_le_div_of_nonneg_right (weighted_le hβ hh p hψ)
    (LeeYang.partition_pos continuous_action).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
