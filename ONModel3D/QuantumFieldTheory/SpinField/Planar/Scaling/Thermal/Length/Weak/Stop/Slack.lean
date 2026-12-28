module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Cut

/-! Before the cutoff, subtract a fixed terminal test from the
available ordinary bridge budget. Beyond the cutoff no further
window can be charged. The remaining budget dominates one more step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (T : Finset D) (P : D → I) (C : ℝ≥0∞) (d : (I → ℝ) → ℝ) (ε : ℝ)

def slack (F : (I → ℝ) → ℝ≥0∞) (a : I) (r : I → ℝ) :=
  if d r ≤ ε then C * flow G T P 1 a r - flow G T P F a r else 0

variable {C d ε} {F : (I → ℝ) → ℝ≥0∞} {r : I → ℝ}

theorem measurable_slack (hd : Measurable d) (hf : Measurable F) (a : I) :
    Measurable (slack G T P C d ε F a) :=
  Measurable.ite (measurableSet_le hd measurable_const)
    (((measurable_flow G T P (F := 1) measurable_const a).const_mul _).sub
      (measurable_flow G T P hf a)) measurable_const

theorem slack_add (he : d r ≤ ε) (a : I) (hc : flow G T P F a r ≤ C * flow G T P 1 a r) :
    flow G T P F a r + slack G T P C d ε F a r = C * flow G T P 1 a r := by
  rw [slack,ite_eq_left he,add_comm,tsub_add_cancel_of_le hc]

theorem step_le (hr : 0 ≤ r) (hf : Measurable F) (hF : Antitone F)
    (he : d r ≤ ε) (h : ∀ i, flow G T P F i r ≤ C * flow G T P 1 i r)
    (a : I) (ha : 0 < r a) :
    step G T P a F r + move G a (slack G T P C d ε F) r ≤ C * step G T P a 1 r := by
  rw [step,step,add_assoc,mul_add]
  refine add_le_add ?_ ?_
  · rw [finishAt,finishAt,Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases h' : a = P v
    · rw [ite_eq_left h',ite_eq_left h',Pi.one_apply,mul_one]
      have hfin : flow G T P 1 a r ≠ ⊤ := by
        rw [flow_one G T P hr]
        exact ENNReal.ofReal_ne_top
      apply (ENNReal.mul_le_mul_iff_left (flow_pos G T P hr ha hv h').ne' hfin).mp
      exact (flow_lower G T P hr hf hF a).trans (h a)
    · rw [ite_eq_right h',ite_eq_right h',mul_zero]
  · rw [move,move,← Finset.sum_add_distrib,move,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add,slack_add G T P he j (h j),mul_left_comm]

private theorem next_zero (hr : 0 ≤ r) (hm : Antitone d) (he : ε < d r) (a : I) :
    nextStep G a r (slack G T P C d ε F) = 0 := by
  refine Finset.sum_eq_zero fun j _ => le_antisymm ?_ zero_le
  refine le_trans (arrival_mono G hr (k := fun _ => 0) ?_) ?_
  · intro t _ hu _
    rw [slack,ite_eq_right (he.trans_le (hm hu)).not_ge]
  · simp [arrival]

theorem slack_next (hC : C ≠ ⊤) (hr : 0 ≤ r) (hf : Measurable F) (hF : Antitone F)
    (hd : Continuous d) (hm : Antitone d)
    (h : ∀ s, 0 ≤ s → s ≤ r → d s ≤ ε → ∀ i, flow G T P F i s ≤ C * flow G T P 1 i s)
    (a : I) : nextStep G a r (slack G T P C d ε F) ≤ slack G T P C d ε F a r := by
  rcases le_or_gt (d r) ε with he|he
  · have hfin : C * flow G T P 1 a r ≠ ⊤ := by
      rw [flow_one G T P hr]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    have h₁ : Measurable (1 : (I → ℝ) → ℝ≥0∞) := measurable_const
    have h₂ := measurable_step G T P a h₁
    conv_rhs => rw [slack,ite_eq_left he]
    apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hfin (h r hr le_rfl he a))
    apply (ENNReal.mul_le_mul_iff_left (Z_pos G r).ne' (Z_finite G r)).mp
    rw [add_mul,recursion G T P a r hf,nextStep_eq G a r
      (fun j => measurable_slack G T P hd.measurable hf j),
      mul_assoc,recursion G T P a r h₁,← stay_mul G a r h₂]
    refine extend G a hr hd hm he (measurable_step G T P a hf) ?_ ?_ ?_
    · intro s hs hu hg
      rw [stay_mul G a s h₂,← recursion G T P a s h₁,← recursion G T P a s hf,← mul_assoc]
      exact mul_le_mul_left (h s hs hu hg a) _
    · intro s hs
      simp only [move,slack,ite_eq_right hs.not_ge,mul_zero,Finset.sum_const_zero]
    · exact fun s hs hu hg ha => step_le G T P hs hf hF hg (h s hs hu hg) a ha
  · rw [next_zero G T P hr hm he a]
    exact zero_le

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
