module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Term
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Factor
import Mathlib.Tactic.Ring

/-! Two-sided comparison after taking a component-sign average. No
division by a marked weight or by a field integral is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange

open ExternalField (Profile action)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit abs_unit)
open ShortArm.Flag (Bond axis)

open MeasureTheory
open Orbit (turn avg)
open Cut (strip)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {R r : ℕ} {w : Profile N} {B D : Finset Bond}

theorem term_average (hr : r < R) (hw : ∀ x, rad x < R → w x a = 0) (hD : D ⊆ B)
    (β : ℝ) (F : Pattern N (box R) → ℝ) (σ : Pattern N (box R)) :
    avg (fun ε => term β a (strip a w) B D F σ *
      tilt a w (flip a (turn (fixed R r D) D ε) σ)) =
      term β a (strip a w) B D (fun τ => factor a w D τ * F τ) σ := by
  rw [Orbit.avg_const_mul]
  by_cases hσ : Flag.weight β B (axis a σ) D = 0
  · simp only [term,hσ,mul_zero,zero_mul]
  rw [relabel hr hw hD hσ]
  unfold term
  ring

theorem exp_comparison {x y d c : ℝ} (he : x = y * Real.exp d) (hy : 0 ≤ y) (hd : |d| ≤ c) :
    x ≤ Real.exp c * y ∧ y ≤ Real.exp c * x := by
  rw [he]
  constructor
  · rw [mul_comm (Real.exp c)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hd).2) hy
  rw [mul_left_comm, ← Real.exp_add]
  refine le_mul_of_one_le_right hy (Real.one_le_exp ?_)
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp (abs_le.mp hd).1

theorem compare_average {I : Type} [Fintype I] [DecidableEq I] {P Q : (I → ℤˣ) → ℝ} {c : ℝ}
    (h : ∀ ε, P ε ≤ c * Q ε ∧ Q ε ≤ c * P ε) :
    avg P ≤ c * avg Q ∧ avg Q ≤ c * avg P := by
  rw [← Orbit.avg_const_mul,← Orbit.avg_const_mul]
  exact ⟨Orbit.avg_mono fun ε => (h ε).1,Orbit.avg_mono fun ε => (h ε).2⟩

theorem compare_integral {Λ : Finset Site} (a : Fin N) (U : Finset Site) (D : Finset Bond)
    {P Q : Pattern N Λ → ℝ} (hP : Continuous P) (hQ : Continuous Q) {c : ℝ}
    (h : ∀ σ,
      avg (fun ε => P (flip a (turn U D ε) σ)) ≤ c * Q σ ∧
      Q σ ≤ c * avg (fun ε => P (flip a (turn U D ε) σ))) :
    (∫ σ, P σ ∂LeeYang.prior ↥Λ N) ≤ c * (∫ σ, Q σ ∂LeeYang.prior ↥Λ N) ∧
    (∫ σ, Q σ ∂LeeYang.prior ↥Λ N) ≤ c * (∫ σ, P σ ∂LeeYang.prior ↥Λ N) := by
  let G := fun σ => avg fun ε => P (flip a (turn U D ε) σ)
  have hG : Continuous G :=
    Orbit.continuous_avg fun _ => hP.comp (FixedCenter.Large.Sign.continuous_flip _)
  have hi := FixedCenter.Large.Sign.integrable_of_continuous hG
  have hj := FixedCenter.Large.Sign.integrable_of_continuous hQ
  rw [← Orbit.integral_avg a U D hP, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono hi (hj.const_mul _) (fun σ => (h σ).1),
    integral_mono hj (hi.const_mul _) (fun σ => (h σ).2)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange
end
