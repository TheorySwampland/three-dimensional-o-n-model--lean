module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition

/-! Reading the physical time on the continuation of an ordinary
bridge. The measurable versions below are defined on all radius
tables and agree with the marked law on every reachable table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length.Weak.Stop (flow)
open Twist.Row.Label (clock continuous_clock)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
  {q : I → ℝ} (a b : I) {F : (I → ℝ) → ℝ}

theorem see_nonneg (hq : 0 ≤ q) (h : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    0 ≤ Chain.see G q a b F :=
  integral_nonneg_of_ae ((Marked.law_bound G a b hq).mono fun _ hr => h _ hr.1 hr.2)

theorem read (hq : 0 ≤ q) (hf : Continuous F) (h : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    ENNReal.ofReal (Chain.see G q a b F) =
      Marked.total G q a b (fun r => ENNReal.ofReal (F r)) := by
  rw [Marked.law_total _ _ _ _ hf.measurable.ennreal_ofReal,Chain.see,
    ofReal_integral_eq_lintegral_ofReal (Chain.integrable_end G hq a b hf)
      ((Marked.law_bound G a b hq).mono fun _ hr => h _ hr.1 hr.2)]

variable (D : Finset Site) (P : Site → I)

theorem flow_read (hq : 0 ≤ q) (hf : Continuous F) (h : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    flow G D P (fun r => ENNReal.ofReal (F r)) a q =
      ENNReal.ofReal (∑ j ∈ D, Chain.see G q a (P j) F) := by
  rw [flow,ENNReal.ofReal_sum_of_nonneg (fun _ _ => see_nonneg G a _ hq h)]
  exact Finset.sum_congr rfl fun _ _ => (read G a _ hq hf h).symm

omit [Fintype I] [DecidableEq I] in
theorem clock_nonneg {r : I → ℝ} (hr : r ≤ q) : 0 ≤ clock q D P r :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hr _)

def mark (i : I) (r : I → ℝ) :=
  Bridge.response G r a b * r i -
    (Marked.total G r a b (fun s => ENNReal.ofReal (s i))).toReal

theorem mark_measurable (i : I) : Measurable (mark G a b i) := by
  have hm : Measurable fun r => Marked.total G r a b (fun s => ENNReal.ofReal (s i)) :=
    Measurable.tsum fun w => Marked.measurable_read G a b
      (measurable_pi_apply i).ennreal_ofReal w
  exact ((continuous_response G _ _).measurable.mul (measurable_pi_apply i)).sub hm.ennreal_toReal

theorem mark_eq (hq : 0 ≤ q) (i : I) :
    mark G a b i q = Chain.see G q a b (fun r => q i - r i) := by
  have hn (r : I → ℝ) (hr : 0 ≤ r) (_ : r ≤ q) : 0 ≤ r i := hr i
  rw [mark,← read G a b hq (continuous_apply i) hn,
    ENNReal.toReal_ofReal (see_nonneg G a b hq hn),
    Chain.see_sub G hq a b continuous_const (continuous_apply i),Chain.see_const G hq]

def receipt (d : Site → ℝ) (a : I) (r : I → ℝ) :=
  ENNReal.ofReal (∑ j ∈ D, ∑ i ∈ D, d i * mark G a (P j) (P i) r)

theorem measurable_receipt (d : Site → ℝ) (y : I) :
    Measurable (receipt G D P d y) := by
  refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_sum _ fun _ _ => ?_)
  exact (mark_measurable ..).const_mul _

theorem receipt_eq (d : Site → ℝ) (hq : 0 ≤ q) :
    receipt G D P d a q = ENNReal.ofReal (Volume.future G D P a q d) := by
  simp only [receipt,Volume.future,mark_eq G _ _ hq]

def measured (d : Site → ℝ) (p r : I → ℝ) :=
  ∑ i ∈ D, d i * (p (P i) - r (P i))

omit [Fintype I] [DecidableEq I] in
theorem measured_continuous (d : Site → ℝ) (p : I → ℝ) :
    Continuous (measured D P d p) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.sub (continuous_apply _)).const_mul _

omit [Fintype I] [DecidableEq I] in
theorem measured_nonneg {d : Site → ℝ} (hd : ∀ i ∈ D, 0 ≤ d i) {p r : I → ℝ} (hr : r ≤ p) :
    0 ≤ measured D P d p r :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hd i hi) (sub_nonneg.mpr (hr _))

theorem receipt_flow (hq : 0 ≤ q) {d : Site → ℝ} (hd : ∀ i ∈ D, 0 ≤ d i) :
    receipt G D P d a q =
      flow G D P (fun r => ENNReal.ofReal (measured D P d q r)) a q := by
  rw [receipt_eq G a D P d hq,flow_read G a D P hq (measured_continuous D P d q)
    (fun _ _ hr => measured_nonneg D P hd hr)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold measured
  rw [Chain.see_sum G hq a (P j) D (f := fun i r => d i * (q (P i) - r (P i)))
    (fun _ => (continuous_const.sub (continuous_apply _)).const_mul _)]
  exact Finset.sum_congr rfl fun _ _ => (Chain.see_mul ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
