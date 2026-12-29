module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The shift of the observation point and the shift of the moving
end are equal. Subtract the endpoint profile before taking a first
moment. Its contribution then cancels in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

/-- Signed moment difference along one angular arm. -/
def row (H : ℝ → ℝ → ℝ) (A N : ℝ) :=
  ∫ l in (2*A)..N, l * (H (N+A/2) (l+A/2) - H N l)

/-- Ordinary average over a full factor-two interval of terminal lengths. -/
def mean (H : ℝ → ℝ → ℝ) (A P : ℝ) :=
  (∫ N in P..2*P, row H A N) / P

def residual (H : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (N l : ℝ) :=
  H N l - E (N-l)

def moment (H : ℝ → ℝ → ℝ) (A N : ℝ) := ∫ l in (2*A)..N, l * H N l

theorem row_eq (H : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (A N : ℝ) :
    row H A N = row (residual H E) A N := by
  simp only [row,residual,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

theorem measurable_moment (hm : Measurable (Function.uncurry H)) (A : ℝ) :
    Measurable (moment H A) := by
  let D := {q : ℝ × ℝ | q.2 ∈ Ioc (2*A) q.1}
  let F (q : ℝ × ℝ) := q.2 * H q.1 q.2
  have hd : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have hf : Measurable F := measurable_snd.mul hm
  have hi : Measurable (fun N => ∫ l, D.indicator F (N,l)) :=
    (hf.indicator hd).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have he : Measurable (fun N => ∫ l in Ioc N (2*A), l * H N l) := by
    have hd' : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioc q.1 (2*A)} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hj := (hf.indicator hd').stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
    have he (N : ℝ) : (∫ l in Ioc N (2*A), l * H N l) =
        ∫ l, {q : ℝ × ℝ | q.2 ∈ Ioc q.1 (2*A)}.indicator F (N,l) := by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    simp_rw [he]
    exact hj
  have h (N : ℝ) : moment H A N = (∫ l, D.indicator F (N,l)) -
      ∫ l in Ioc N (2*A), l * H N l := by
    rw [moment,intervalIntegral,← integral_indicator (s := Ioc (2*A) N) measurableSet_Ioc]
    rfl
  rw [funext h]
  exact hi.sub he

def Quota (H : ℝ → ℝ → ℝ) (A P c : ℝ) : Prop :=
  ∀ N, P ≤ N → IntervalIntegrable (H N) volume (2*A) N ∧
    (∫ l in (2*A)..N, |H N l|) ≤ c

theorem Quota.limit {u v D : ℝ} (h : Quota H A P c) (hn : P ≤ N)
    (hu : 2*A ≤ u) (huv : u ≤ v) (hv : v ≤ N)
    {f : ℝ → ℝ} (hf : ∀ l ∈ Icc u v, |f l| ≤ D) (hp : 0 ≤ D) :
    |∫ l in u..v, f l * H N l| ≤ D * c := by
  have hi := (h N hn).1.abs
  have hj : IntervalIntegrable (fun l => |H N l|) volume u v :=
    hi.mono_set (by rw [uIcc_of_le huv,uIcc_of_le (hu.trans (huv.trans hv))]; exact Icc_subset_Icc hu hv)
  have hh := intervalIntegral.integral_mono_interval hu huv hv (.of_forall fun _ => abs_nonneg _) hi
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le huv ?_ (hj.const_mul D)).trans ?_
  · filter_upwards with l hl
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf l (Ioc_subset_Icc_self hl)) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hh.trans (h N hn).2) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
