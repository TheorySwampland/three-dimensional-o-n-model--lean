module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Time

/-! The one-visit recursion of `switch/visit/ordinary.md`. Before the first
arrival at `x`, the double charge there propagates without a terminal term.
On arrival it reduces to an ordinary source times the remaining squared
radius. Comparison gives two bounds without dividing by a source weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem pairSource_at_start (q : I → ℝ) (b x : I) :
    pairSource g q x b x = q x * source g q x b := by
  have h : source g q x b = source g q b x := by
    rw [source_eq,source_eq,response_comm]
  rw [h,pairSource,source,sq,mul_div_mul_left_eq_div]
  ring

theorem pairSource_at_end (q : I → ℝ) (a x : I) :
    pairSource g q a x x = q x * source g q a x := by
  rw [pairSource,source,sq,mul_div_mul_right_eq_div]
  ring

theorem pairResponse_at_start (q : I → ℝ) (b x : I) :
    pairResponse g q x b x = q x * response g q x b := by
  rw [pairResponse,pairSource_at_start,response_eq,mul_div_assoc]

variable [DecidableEq I]

theorem pairSource_before_visit {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) (ha : a ≠ x) :
    pairSource g q a b x =
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
        pairSource g (Function.update q a t) j b x := by
  apply (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [pairSource_step g q hq,ite_eq_right ha,zero_add,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [intervalIntegral.integral_div,mul_div_assoc]

/-- The first-visit boundary equation. In particular `a = b` does not
produce a terminal term at any site other than the marked vertex. -/
theorem pairSource_visit (q : I → ℝ) (hq : 0 ≤ q) (a b x : I) :
    pairSource g q a b x =
      if a = x then q x * source g q a b else
        ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
          pairSource g (Function.update q a t) j b x := by
  split
  · rename_i he
    subst a
    exact pairSource_at_start g q b x
  · exact pairSource_before_visit g hq a b x ‹_›

namespace Sector

/-- Compare a single hit with an ordinary chain whose response dominates
the continuation at the marked site on every reachable remaining graph. -/
theorem visit_le {Q : I → ℝ} (hQ : 0 ≤ Q) (a b x u : I) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, 0 ≤ q → q ≤ Q → q x * source g q x b ≤ C * source g q x u) :
    pairSource g Q a b x ≤ C * source g Q a u := by
  refine Sector.compare g (F := fun i q => pairSource g q i b x)
    (G := fun i q => C * source g q i u) (fun i => continuous_pairSource g i b x)
    (fun i => continuous_const.mul (continuous_source g i u)) hQ ?_ a
  intro q hq hle i
  by_cases hi : i = x
  · subst i
    left
    rw [pairSource_at_start]
    exact h q hq hle
  right
  rw [pairSource_before_visit g hq i b x hi]
  refine sub_le_sub_left ?_ _
  have ht : 0 ≤ (if i = u then ∫ t in (0 : ℝ)..q i,
      vacuum g (Function.update q i t) else 0) := by
    split
    · exact intervalIntegral.integral_nonneg (show 0 ≤ q i from hq i)
        fun t _ => (vacuum_pos g _).le
    · exact le_rfl
  rw [source_step g q hq i u,mul_add,Finset.mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC ht))
  exact Finset.sum_le_sum fun j _ => by
    rw [intervalIntegral.integral_const_mul,mul_left_comm]

end Sector

theorem pairSource_le_source {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    pairSource g q a b x ≤ q x * source g q a b :=
  Sector.visit_le g hq a b x b (hq x) fun r _ hr =>
    mul_le_mul_of_nonneg_right (hr x) (source_nonneg g r x b)

theorem remainingSource_nonneg {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    0 ≤ q x * source g q a b - pairSource g q a b x / 2 := by
  have h := pairSource_le_source g hq a b x
  linarith only [h,pairSource_nonneg g hq a b x]

theorem pairResponse_le_response {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    pairResponse g q a b x ≤ q x * response g q a b := by
  rw [pairResponse,response_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (pairSource_le_source g hq a b x) (vacuum_pos g q).le

/-- Bound the continuation after the first hit by the undepleted response. -/
theorem pairResponse_le_product {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    pairResponse g q a b x ≤ response g q a x * response g q x b := by
  have h : pairSource g q a b x ≤ response g q x b * source g q a x := by
    refine Sector.visit_le g hq a b x x (response_nonneg g q x b) ?_
    intro r hr h
    rw [source_eq,source_eq,response_self g hr]
    calc
      _ ≤ r x * (vacuum g r * response g q x b) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (response_mono g h x b) (vacuum_pos g r).le) (hr x)
      _ = _ := by ring
  rw [pairResponse,mul_comm,response_eq g q a x,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (vacuum_pos g q).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
