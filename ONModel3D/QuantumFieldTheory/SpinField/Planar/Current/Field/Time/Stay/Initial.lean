module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Before
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase

/-! Compute the terminal allowance on the original ordinary
bridge. The deterministic exceptional set is charged only once,
independently of which translates have been selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Bridge.Chain (see see_const see_mul)
open Twist.Row.Jump (mean normal normal_pos)
open Twist.Row.Label (clock continuous_clock)
open Scaling.Thermal.Length.Weak (erase erase_nonneg ghost response_erase)
open Scaling.Thermal.Length.Weak.Stop (flow)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {s t : ℕ} {q : I → ℝ} (P : Site → I) (a b : I)

theorem see_add (hq : 0 ≤ q) {F : (I → ℝ) → ℝ} (hf : Continuous F) (c : ℝ) :
    see G q a b (fun r => c + F r) = Bridge.response G q a b * c + see G q a b F := by
  rw [← see_const G hq,see,see,see]
  exact integral_add (Bridge.Chain.integrable_end G hq a b continuous_const)
    (Bridge.Chain.integrable_end G hq a b hf)

theorem initial (ht : 1 ≤ t) (hs : 1 ≤ s) (hq : 0 ≤ q) (A : Finset Site) :
    flow G (box (3*s)) P (allowance q P s t A) a q =
      ENNReal.ofReal (normal s t * ((Volume.unit t + 1) *
        (∑ v ∈ box (3*s), Bridge.response G q a (P v)) + Volume.total G (box (3*s)) P a q A)) := by
  let c := Volume.unit t + 1
  have hc : 0 ≤ c := add_nonneg (Volume.unit_pos ht).le zero_le_one
  have hf := continuous_clock q A P
  have hm : Continuous (fun r => normal s t * (c + clock q A P r)) :=
    continuous_const.mul (continuous_const.add hf)
  unfold allowance
  rw [flow_read G a _ P hq hm (fun _ _ he =>
    mul_nonneg (normal_pos hs t).le (add_nonneg hc (clock_nonneg _ _ he)))]
  simp_rw [see_mul G,see_add G _ _ hq hf c]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,mul_comm (Volume.unit t + 1)]
  rfl

theorem initial_erased (S : Finset I) {h : ℝ} (hh : 0 ≤ h) {Q : Option I → ℝ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hq : 0 ≤ Q) (A : Finset Site) :
    flow (ghost G S hh) (box (3*s)) (some ∘ P)
      (allowance (erase*Q) (some ∘ P) s t A) (some a) (erase*Q) =
      ENNReal.ofReal (normal s t * ((Volume.unit t + 1) *
        (∑ v ∈ box (3*s), Bridge.response G (Q ∘ some) a (P v)) +
          Volume.total G (box (3*s)) P a (Q ∘ some) A)) := by
  have hnone : (erase*Q : Option I → ℝ) none = 0 := by simp [erase]
  have hp : (erase*Q) ∘ some = Q ∘ some := by funext i; simp [erase]
  rw [initial _ _ _ ht hs (mul_nonneg erase_nonneg hq)]
  simp only [Function.comp_apply,response_erase]
  apply congrArg ENNReal.ofReal
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply]
  rw [Erase.reading G S hh hnone a (P v) (continuous_clock (erase*Q) A (some ∘ P)).measurable,hp]
  simp only [clock,Function.comp_apply,Pi.mul_apply,erase,one_mul]
  rfl

omit [DecidableEq I] in
theorem sum_eq_mean (s : ℕ) (q : I → ℝ) :
    (∑ v ∈ box (3*s), Bridge.response G q a (P v)) =
      (box (3*s)).card * mean G q P (box (3*s)) a := by
  have hp : 0 < ((box (3*s)).card:ℝ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  exact (mul_div_cancel₀ _ hp.ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
