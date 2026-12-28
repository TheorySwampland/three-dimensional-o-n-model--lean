module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Test
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enter

/-! At any fixed radius the intact diagonal gives a finite price,
also for a path that starts with a reduced field clock and arbitrary
physical clocks outside the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open MeasureTheory NonGaussian.Bridge Arrival Weak
open Current.Twist.Row.Jump (mean)
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {p u : I → ℝ} {b : I} {A : I → Prop}

theorem first (hp : 0 ≤ p) (hu : 0 ≤ u) (hU : u ≤ 1) (ht : ∀ j, j ≠ b → u j = 1)
    (a : I) (T : Finset α) (F : α → I) {f : ℝ} (hf : 0 ≤ f)
    (ha : ∀ j, A j → j ≠ b ∧ p j = 1 ∧ ∃ i ∈ T, F i = j)
    (hm : ∀ j, A j → response G p j b ≤ f) :
    (reach G p a b A).toReal ≤ f * ∑ i ∈ T, response G (u*p) a (F i) := by
  let R (i : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j (F i))
  let H (j : I) (r : I → ℝ) := ∑ i ∈ T, R i j r
  have hr (i : α) (j : I) : Measurable (R i j) :=
    (continuous_response G j (F i)).measurable.ennreal_ofReal
  have hh (j : I) : Measurable (H j) := Finset.measurable_sum _ fun i _ => hr i j
  have hq := mul_nonneg hu hp
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hf (Finset.sum_nonneg fun _ _ => response_nonneg ..))).mp
  rw [ENNReal.ofReal_toReal (reach_finite G hp),ENNReal.ofReal_mul hf,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg G (u*p) a (F i))]
  refine le_trans ?_ (mul_le_mul_right
    (Finset.sum_le_sum fun i (_ : i ∈ T) => visit_le G (a := a) (b := F i) (B := A) hq) _)
  simp_rw [visit_self G hq]
  rw [← enter_sum G T hr,← enter_mul G _ hh,reach_cut G hp,enter]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (Weak.forget b A).injective _)
  refine tsum_le_tsum fun v => ?_
  have he (i : I) (hi : i ∈ v.val.1) := ht i (v.property.2.2 i hi)
  refine le_trans ?_ (arrival_delete_from G hp hu hU a v.val.2 he
    ((hh v.val.2).const_mul (ENNReal.ofReal f)))
  refine arrival_mono G hp fun t ht' h₁ h₂ => ?_
  refine (ENNReal.ofReal_le_ofReal
    ((response_mono G h₁ v.val.2 b).trans (hm _ v.property.1))).trans ?_
  refine le_mul_of_one_le_right zero_le ?_
  obtain ⟨hb,hj,i,hi,heq⟩ := ha _ v.property.1
  unfold H
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => R k v.val.2 (u*t 0))
    (fun _ _ => zero_le) hi)
  unfold R
  rw [heq,response_self G (mul_nonneg hu ht'),Pi.mul_apply,ht _ hb,
    h₂ _ (fun he => v.property.2.1 _ he v.property.1),hj,one_mul,ENNReal.ofReal_one]

theorem test_finite {N l t : ℕ} (π : ↥(box N) → I) (S : Finset I) (β : ℝ)
    (hl : 1 ≤ l) :
    Test G π S β (((box (3*t)).card:ℝ) * level β t ^ 2) l t := by
  intro w p hm q hq _ hc a _ h hh v hv _ f hf _ hv'
  let F := π ∘ place N w
  have hu (j : Option I) (hj : Source.physical (fun i => p i ∈ box t) j) :
      j ≠ none ∧ Source.table q v j = 1 ∧ ∃ x ∈ box (3*t), (some ∘ F) x = j := by
    cases j with
    | none => exact False.elim hj
    | some i =>
      have hi := Critical.Cut.box_subset (Nat.le_mul_of_pos_left t hl)
        (show p i ∈ box t from hj)
      have he := hm.recover i hi
      refine ⟨by simp,?_,p i,Critical.Cut.box_subset (by omega : t ≤ 3*t) hj,congrArg some he⟩
      have hs : cube w (l*t) (place N w (p i)) := by
        rw [cube,place_eq hc.room _ hi,add_sub_cancel_left]
        exact hi
      have hf' := hc.intact _ hs
      rw [Function.comp_apply,he] at hf'
      exact hf'
  have hx : ∀ i : Option I, i ≠ none → erase i = 1 := by
    rintro (_|i) hi
    · exact (hi rfl).elim
    rfl
  have hy := Remote.first (ghost G S hh) (Source.table_nonneg hq hv.le)
    erase_nonneg erase_le hx (some a) (box (3*t)) (some ∘ F) hf.le hu (by
      rintro (_|i) hi
      · exact False.elim hi
      · exact hv' i (Critical.Cut.box_subset (show t ≤ 3*t by omega) hi))
  simp only [Function.comp_apply,response_erase] at hy
  refine (mul_le_mul_of_nonneg_right hy (sq_nonneg _)).trans_eq ?_
  have hcard : 0 < ((box (3*t)).card:ℝ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  change f * (∑ x ∈ box (3*t), response G q a (F x)) * _ =
    _ * mean G q F (box (3*t)) a * f
  unfold mean
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
