module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Damage

/-! Disclose the field path exactly up to the first contact with the
field vertex. Whether a target was reached is now a test of the strict
prefix alone. The remaining terminal mass includes the field radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Loss

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {b : I} {A : I → Prop}

omit [Fintype I] [DecidableEq I] in
private theorem prior_eq (hb : ¬ A b) (p : Entry (· = b)) (v : List I) :
    priorMark b A (p.word v) = mark A p.val.1 := by
  unfold priorMark mark
  by_cases h : ∃ x ∈ p.val.1, A x
  · obtain ⟨x,hx,hx'⟩ := h
    have he : Height.First A (· ≠ b) p.val.1 :=
      Height.first_of_forall hx hx' p.property.2.1
    rw [Cut.word,ite_eq_left ((Height.first_suffix_iff ⟨x,hx,hx'⟩).mpr he), ite_eq_left ⟨x,hx,hx'⟩]
  · have hl : ¬ Height.First A (· ≠ b) (p.word v) := by
      rw [Cut.word,Height.first_append_iff (fun i hi hi' => h ⟨i,hi,hi'⟩),p.property.1,
        Height.first_cons]
      simp [hb]
    rw [ite_eq_right h, ite_eq_right hl]

theorem prior_end (hq : 0 ≤ q) (a : I) (hb : ¬ A b) :
    reach G q a b A = ∑' p : Entry (· = b), mark A p.val.1 *
      arrival G q a p.val.2 p.val.1 (fun t => ENNReal.ofReal (response G (t 0) p.val.2 b)) := by
  have hs (w : List I) (hw : priorMark b A w * ordinary G q a b w ≠ 0) :
      Height.First (· = b) (fun _ => True) w := by
    have hn : ordinary G q a b w ≠ 0 := right_ne_zero_of_mul hw
    exact Height.first_of_forall (List.mem_of_getLast? (ordinary_ends _ _ hn).2) rfl (by simp)
  unfold reach tested
  rw [Cut.supported _ hs]
  refine tsum_congr fun p => ?_
  simp_rw [prior_eq hb p, ENNReal.tsum_mul_left]
  rw [← arrival_total G hq]
  rfl

private theorem arrival_add (q : I → ℝ) (a j : I) (w : List I)
    {F H : History I → ℝ≥0∞} (hf : Measurable F) (hh : Measurable H) :
    arrival G q a j w (fun t => F t + H t) =
      arrival G q a j w F + arrival G q a j w H := by
  let U (i : Bool) := if i then F else H
  have hm (i : Bool) : Measurable (U i) := by
    cases i
    · exact hh
    · exact hf
  simpa only [Fintype.sum_bool,U,ite_true,Bool.false_eq_true,ite_false] using
    arrival_sum G Finset.univ q a j w hm

def kept (q : I → ℝ) (a b : I) (A : I → Prop) (d : (I → ℝ) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∑' p : Entry (· = b), mark A p.val.1 * arrival G q a p.val.2 p.val.1
    (fun t => if d (t 0) ≤ ε then ENNReal.ofReal (response G (t 0) p.val.2 b) else 0)

theorem kept_le (hq : 0 ≤ q) (a : I) (hb : ¬ A b) (d : (I → ℝ) → ℝ) (ε : ℝ) :
    kept G q a b A d ε ≤ reach G q a b A := by
  rw [prior_end G hq a hb]
  refine tsum_le_tsum fun p => mul_le_mul_right (arrival_mono G hq ?_) _
  intro t _ _ _
  split
  · exact le_rfl
  · exact zero_le

theorem markov {α : Type} (T : Finset α) (P : α → I)
    (hq : 0 ≤ q) (a : I) (hb : ¬ A b) (ε : ℝ) :
    ENNReal.ofReal ε * reach G q a b A ≤
      ENNReal.ofReal ε * kept G q a b A (damage G q T P) ε + incurred G q T P a b := by
  rw [prior_end G hq a hb,kept,incurred,enter,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← Summable.tsum_add (CompleteLattice.summable) (CompleteLattice.summable)]
  refine tsum_le_tsum fun p => ?_
  by_cases h : ∃ i ∈ p.val.1, A i
  · simp only [mark,ite_eq_left h,one_mul]
    let R (t : History I) := ENNReal.ofReal (response G (t 0) p.val.2 b)
    let D (t : History I) := damage G q T P (t 0)
    let F (t : History I) := if D t ≤ ε then R t else 0
    have hr : Measurable R :=
      ((continuous_response G p.val.2 b).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
    have hd : Measurable D := (damage_continuous G q T P).measurable.comp (measurable_pi_apply 0)
    have hf : Measurable F := Measurable.ite (measurableSet_le hd measurable_const) hr measurable_const
    rw [← arrival_const_mul G _ _ _ _ _ hr, ← arrival_const_mul G _ _ _ _ _ hf,
      ← arrival_add G _ _ _ _ (hf.const_mul _) (H := fun t => R t * ENNReal.ofReal (D t)) (hr.mul hd.ennreal_ofReal)]
    refine arrival_mono G hq fun t _ _ _ => ?_
    unfold F
    by_cases ht : D t ≤ ε
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_right zero_le
    · rw [ite_eq_right ht,mul_zero,zero_add,mul_comm]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_not_ge ht)) _
  · simp only [mark,ite_eq_right h,zero_mul,mul_zero,zero_add]
    exact zero_le

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
