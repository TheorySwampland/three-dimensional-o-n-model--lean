module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Paired
public import Mathlib.Tactic.LinearCombination

/-! # Independent horizontal and transverse signs at each end -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

open Critical.AxialComparison
variable {P Q : Chart V} {l k : V → ℕ}

variable {ε : ℝ} {A B : (V → Bool) → (V → Bool) → ℝ} {α β : (V → Bool) → ℝ}

theorem assignments (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (he : ε^2 = 1) (ha : Transform ε i A α) (hb : Transform ε j B β)
    (f g : V → V) (a b : V → Circle) (z : Circle) :
    (∑ r, ∑ s, ∑ p, ∑ q, A r s * B p q *
      joint S T (graphWeight x y J) (axial i f a r s) (spin z (axial j g b p q))) =
      signCount V * ∑ s, ∑ q, α s * β q *
        parity S T (graphWeight x y J) ε (orient f a s) (spin z (orient g b q)) := by
  let W := graphWeight x y J
  let H (r s p q : V → Bool) := A r s * B p q *
    joint S T W (axial i f a r s) (spin z (axial j g b p q))
  let F s q := α s * β q * parity S T W ε (orient f a s) (spin z (orient g b q))
  let R r s p q := H r (choice (r i) s) p (choice (p j) q)
  have hs (r s p q) : R r s p q + R r s (choice false p) q = 2 * F s q := by
    unfold R H F
    simp only [ha _ _,hb _ _,reverse_choice,spin_reverse]
    rw [show choice false p j = !(p j) by rfl]
    unfold W
    have h := paired S T x y J he (r i) (p j) (orient f a s) (spin z (orient g b q))
    linear_combination α s * β q * h
  have hr (r s) : (∑ p, ∑ q, R r s p q) = ∑ _p : V → Bool, ∑ q, F s q := by
    have ht : (∑ p, ∑ q, R r s (choice false p) q) = ∑ p, ∑ q, R r s p q :=
      Equiv.sum_comp (choice_twice false).toPerm (fun p => ∑ q, R r s p q)
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [two_mul]
    calc
      _ = (∑ p, ∑ q, R r s p q) + ∑ p, ∑ q, R r s (choice false p) q := by rw [ht]
      _ = _ := by simp only [← Finset.sum_add_distrib,hs,Finset.mul_sum]
  calc
    _ = ∑ r, ∑ s, ∑ p, ∑ q, R r s p q := by
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      refine Fintype.sum_equiv (choice_twice (r i)).toPerm _ _ fun s =>
        Finset.sum_congr rfl fun p _ => ?_
      exact Equiv.sum_comp (choice_twice (p j)).toPerm (H r (choice (r i) s) p)
    _ = signCount V * ∑ s, ∑ q, F s q := by
      simp only [hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
        signCount,sq,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
