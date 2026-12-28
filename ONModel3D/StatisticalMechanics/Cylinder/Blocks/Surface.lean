module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Boundary
import Mathlib.Tactic

/-! The boundary flux has fourth-moment norm at most a constant times the surface area. -/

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

theorem bond_four (c : Fin N) (i j : X) (σ : X → Spin N) :
    bond (cov β p h) c i j σ ^ 4 ≤
      8 * (cov β p h σ i ^ 4 + cov β p h σ j ^ 4) := by
  have hm (i : X) : |(σ i).val c| ≤ 1 :=
    (PiLp.norm_apply_le (σ i).val c).trans_eq (norm_eq_of_mem_sphere (σ i))
  exact (sub_four _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_four_le (hm j)) (mul_four_le (hm i))) (by norm_num))

namespace Input

variable (H : Input β p h c f C D K)

include H

theorem incoming_bound (hK : 0 ≤ K) (d : Fin 3) (i : X) :
    lpNorm (incoming β p h c d i) 4 (Ghost.law N β p h) ≤ 2 * (K+1) := by
  let μ := Ghost.law N β p h
  let j := i - step p d
  have hx (l : X) : Continuous (fun σ : X → Spin N => cov β p h σ l) := continuous_cov l
  have hi (l : X) : Integrable (fun σ : X → Spin N => cov β p h σ l ^ 4) μ :=
    integrable_on μ ((hx l).pow 4)
  have hc : Continuous (incoming β p h c d i) := continuous_incoming c d i
  refine fourth_le hc (by positivity) ?_
  refine (integral_mono (integrable_on μ (hc.pow 4))
    (((hi j).add (hi i)).const_mul 8) (bond_four c j i)).trans ?_
  rw [integral_const_mul, integral_add' (hi j) (hi i), mul_pow]
  have hk : K ≤ (K+1)^4 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
  unfold μ
  linarith only [H.fourth_cov i, H.fourth_cov j, hk]

theorem surface (hK : 0 ≤ K) (d : Fin 3) (i j : X) :
    lpNorm (fun σ => incoming β p h c d i σ - incoming β p h c d j σ) 4
      (Ghost.law N β p h) ≤ 4 * (K+1) := by
  have hi : Continuous (incoming β p h c d i) := continuous_incoming c d i
  refine (lpNorm_sub_le (hi.memLp_of_hasCompactSupport (.of_compactSpace _))
    (g := incoming β p h c d j) (by norm_num : (1:ENNReal) ≤ 4)).trans ?_
  exact (add_le_add (H.incoming_bound hK d i) (H.incoming_bound hK d j)).trans_eq (by ring)

theorem surface_sum (hK : 0 ≤ K) (k : ℕ) (d : Fin 3) (i : X) :
    lpNorm (fun σ => ∑ y ∈ face k d,
      (incoming β p h c d (i + p (point d y k)) σ -
       incoming β p h c d (i + p (point d y 0)) σ)) 4 (Ghost.law N β p h) ≤
      (k:ℝ)^2 * (4 * (K+1)) := by
  refine (fourth_sum _ _
    (fun y _ => (continuous_incoming c d _).sub (continuous_incoming c d _))).trans ?_
  refine (sum_le_sum (fun y _ => H.surface hK d (i + p (point d y k)) (i + p (point d y 0)))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, face_card, Nat.cast_pow]

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
