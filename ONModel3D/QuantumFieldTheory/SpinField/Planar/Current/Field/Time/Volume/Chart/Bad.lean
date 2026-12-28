module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge weak short dipoles at a stopping rule to the loss of
their initial responses. In each of the two pairings the endpoint
sum is bounded by a window row, and the translated starting sites
are counted at most once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open MeasureTheory NonGaussian Twist.Row
open Threshold (axial axial_pos boxSum_pos)
open Bridge.Chain.Adaptive (axisStep)
open Relative.Probe (frame)
open Retain (Arrival Panel)
open Retain.Calm (Indexed domain Comparable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {i k : ℕ} {x : Site} {δ : ℝ}

def bad (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (i : ℕ) (p : S.I → ℝ) (x : Site) : ℝ :=
  if Bridge.response S.graph p (S.P x) (S.P (x + axisStep i)) < axial ν (2^i) / 4
    then 1 else 0

theorem bad_range (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (i : ℕ) (p : S.I → ℝ) (x : Site) : bad ν S i p x ∈ Set.Icc (0:ℝ) 1 := by
  unfold bad
  split <;> simp

theorem bad_le (hν : IsFreeBoundaryState betaChi ν) {p : S.I → ℝ} (hp : p ≤ S.q)
    (hl : axial ν (2^i) / 2 ≤ Bridge.response S.graph S.q (S.P x) (S.P (x + axisStep i))) :
    bad ν S i p x ≤ 4 / axial ν (2^i) *
      (Bridge.response S.graph S.q (S.P x) (S.P (x + axisStep i)) -
        Bridge.response S.graph p (S.P x) (S.P (x + axisStep i))) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (axial_pos hν _)]
  unfold bad
  split
  · rename_i h
    rw [one_mul]
    linarith only [h, hl]
  rw [zero_mul]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Bridge.response_mono S.graph hp _ _))

theorem incoming (hi : Indexed S) (hs : frame S.o k ⊆ domain S)
    {T : Finset Site} {f : Site → Site} (he : Set.InjOn f T)
    (hf : ∀ x ∈ T, f x ∈ frame S.o k) :
    (∑ x ∈ T, Bridge.response S.graph S.q S.a (S.P (f x))) ≤ S.row k := by
  have hu : Set.InjOn (S.P ∘ f) T := fun x hx y hy h =>
    he hx hy ((hi.right (hs (hf x hx))).symm.trans
      ((congrArg S.loc h).trans (hi.right (hs (hf y hy)))))
  have hx : T.image (S.P ∘ f) ⊆ S.panel k := by
    refine Finset.image_subset_iff.mpr fun x h => ?_
    rw [Function.comp_apply, Arrival.mem_panel, hi.right (hs (hf x h))]
    exact hf x h
  refine (Finset.sum_image (f := Bridge.response S.graph S.q S.a) hu).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hx fun _ _ _ => Bridge.response_nonneg ..

private theorem crossing (hν : IsFreeBoundaryState betaChi ν)
    (hi : Indexed S) (hs : frame S.o k ⊆ domain S)
    (hp : Panel ν k S.graph S.q S.loc (S.panel k)) (ho : S.o = 0)
    {y : Site} (hx : x ∈ frame S.o k) (hy : y ∈ frame S.o k) :
    (∑ b ∈ box (3*2^k),
      (Bridge.response S.graph S.q S.a (S.P x) * Bridge.response S.graph S.q (S.P b) (S.P y) +
       Bridge.response S.graph S.q S.a (S.P y) * Bridge.response S.graph S.q (S.P b) (S.P x)) / 2) ≤
      (Bridge.response S.graph S.q S.a (S.P x) + Bridge.response S.graph S.q S.a (S.P y)) *
        (rowCost * boxSum ν (2^k)) / 2 := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (window_row hν hi hs hp ho hy) (Bridge.response_nonneg ..))
    (mul_le_mul_of_nonneg_left (window_row hν hi hs hp ho hx) (Bridge.response_nonneg ..))) zero_le_two

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ}

theorem bad_bound (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S)
    (hs : frame S.o k ⊆ domain S) (hc : Comparable ν S k)
    (hu : Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ)
    (hf : ∀ x ∈ frame S.o k, S.q (S.P x) = 1) (ho : S.o = 0) (hq : 0 ≤ S.q)
    (hik : i ≤ k) (h : Dominated S.graph S.q S.a μ a p) :
    Paid μ (fun ω => (∑ x ∈ box (3*2^k), bad ν S i (p ω) x) *
      ∑ b ∈ box (3*2^k), Bridge.response S.graph (p ω) (a ω) (S.P b))
        (4 * rowCost * boxSum ν (2^k) / axial ν (2^i) * S.row k) := by
  let D := box (3*2^k)
  have hd := Paid.sum D fun x _ => Paid.sum D fun b _ =>
    h.drop hq (S.P b) (S.P x) (S.P (x + axisStep i))
  have ht := div_nonneg (by norm_num : (0:ℝ) ≤ 4) (axial_pos hν (2^i)).le
  refine (hd.scale ht).mono ?_ ?_
  · filter_upwards [h.inside] with ω hω
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm (bad ..), mul_left_comm (4 / axial ν (2^i))]
    exact mul_le_mul_of_nonneg_left
      (bad_le hν hω.2 (axis_lower hi hs hu hf ho hik hx)) (Bridge.response_nonneg ..)
  have hp := panel hi hc hu hf
  have hm := incoming hi hs (T := D) (f := id) (Set.injOn_id _)
    (fun _ hx => (axis_frame ho hik hx).1)
  have hn := incoming hi hs (T := D) (f := fun x => x + axisStep i)
    (fun _ _ _ _ e => add_right_cancel e) (fun _ hx => (axis_frame ho hik hx).2)
  have hr := mul_nonneg rowCost_pos.le (boxSum_pos hν (2^k)).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
    crossing hν hi hs hp ho (axis_frame ho hik hx).1 (axis_frame ho hik hx).2) ht).trans ?_
  rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hm hn) hr) zero_le_two) ht).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
end
