module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Bound

/-! Draw the tip stack first. Every resulting stack selects an
origin stack, common to both choices of the sign. The composed
ensemble uses the same stage for every draw. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired

open Collision Filter
open Collision.Coupled (both pair useStack time)
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble)
open scoped Topology


variable {ν : Path} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
    {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Evolution.Band} {S : Stack} {k d : ℕ} {v w : ℝ × ℝ}
    {V W : Bool → ℝ × ℝ} {E H L M C α γ β : ℝ}

theorem compose_at {U : Tail} {Y : Ensemble} {D : Stack → Ensemble}
    (hy : ResultAt U Q A S Y true k (2+d) w W H L)
    (hx : ∀ R ∈ Y.support, ResultAt U Q A R (D R) false 0 (k+k+2+d) v V E M)
    (hc : ∀ p, Evolution.size (V p) ≤ C) :
    JointAt U Q A S (Cloud.act D Y) k d v w V W (2*Evolution.size w*E + 2*C*|H|) where
  prob := hy.prob.act fun R hr => (hx R hr).prob
  fit R hr := by
    obtain ⟨R',hR',hR⟩ := Cloud.mem_act hr
    exact (hx R' hR').fit R hR
  bound p := by
    filter_upwards [hy.right (V p) p,(eventually_all_finset Y.support).mpr fun R hr =>
      (hx R hr).left w p] with a ha hb P N hp hn
    have h₁ := hy.prob.bound (f := fun R => both p (D R) (ν a.2) z k v w a P N)
      (g := fun R => pair (ν a.2) z (useStack p R) k (V p) w a P N)
      (fun R hR => hb R hR hp hn)
    have h₂ := ha hp hn
    rw [both,Cloud.sum_act]
    refine (abs_sub_le _ _ _).trans (add_le_add h₁ (h₂.trans ?_))
    exact (mul_le_mul_of_nonneg_left (le_abs_self H)
      (mul_nonneg zero_le_two (Evolution.size_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc p) zero_le_two) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired
