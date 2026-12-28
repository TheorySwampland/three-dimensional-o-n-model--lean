module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Correction
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Surface
import Mathlib.Tactic

/-! Combining surface and volume contributions to the fourth-moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {β h : ℝ} {p : Site →+ X} {c : Fin N}

variable {K : ℝ} {f C : (X → Spin N) → X → ℝ} {D : (X → Spin N) → X → X → ℝ}

def constant (β : ℝ) (r : ℕ) (K : ℝ) :=
  128 * (256 * coefficient β r ^ 4 + (12*β*(K+1))^4) + 18*K

theorem constant_nonneg (_hβ : 0 < β) (r : ℕ) (hK : 0 ≤ K) : 0 ≤ constant β r K := by
  unfold constant
  positivity

theorem constant_ge (β : ℝ) (r : ℕ) (K : ℝ) : 18*K ≤ constant β r K := by
  rw [constant]
  exact le_add_of_nonneg_left (by positivity)

namespace Input

variable (H : Input β p h c f C D K)

include H

theorem boundary_bound (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ}
    (hi : Set.InjOn p (Typical.cube k : Set Site)) (i : X) :
    (∫ σ, boundary β p h c (box p i k) σ ^ 4 ∂Ghost.law N β p h) ≤
      (12*β*(K+1))^4 * k^8 := by
  let μ := Ghost.law N β p h
  let F (d : Fin 3) (σ : X → Spin N) := ∑ y ∈ face k d,
    (incoming β p h c d (i + p (point d y k)) σ -
     incoming β p h c d (i + p (point d y 0)) σ)
  let g (σ : X → Spin N) := ∑ d, F d σ
  have hf (d : Fin 3) : Continuous (F d) := continuous_finsetSum _ fun _ _ =>
    (continuous_incoming c d _).sub (continuous_incoming c d _)
  have hg : lpNorm g 4 μ ≤ 3 * ((k:ℝ)^2 * (4 * (K+1))) := by
    refine (fourth_sum μ F (fun d _ => hf d)).trans ?_
    refine (sum_le_sum fun d _ => H.surface_sum hK k d i).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
  have he : boundary β p h c (box p i k) = β • g := funext fun σ => boundary_box hi i σ
  rw [← fourth _ (continuous_boundary _ _), he, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hβ.le]
  refine (pow_le_pow_left₀ (mul_nonneg hβ.le lpNorm_nonneg)
    (mul_le_mul_of_nonneg_left hg hβ.le) 4).trans_eq ?_
  ring

theorem global (hc : c ≠ 0) :
    (∫ σ, (∑ i, Sign.field β p h σ i * f σ i) ^ 4 ∂Ghost.law N β p h) ≤
      18 * K * Fintype.card X ^ 2 := by
  have hh := H.bound_by_boundary hc univ
  rw [torque_univ, boundary_univ] at hh
  simpa only [Pi.zero_apply, zero_pow (by decide : (4:ℕ) ≠ 0), integral_zero,
    zero_add, mul_zero, card_univ, mul_assoc, block, load] using hh

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
