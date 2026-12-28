module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! Delete the field from each prefix which really hits the target
before reaching the field. This includes the intact diagonal estimate
for arbitrary finite-scale single-root tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A : I → Prop}

private def forget (b : I) (A : I → Prop) : Cut A (· ≠ b) ↪ Entry A where
  toFun p := ⟨p.val, p.property.1,p.property.2.1,fun _ _ => trivial⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun p : Entry A => p.val) h)

theorem reach_enter (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ i, i ≠ b → q i = 1)
    {H : I → (I → ℝ) → ℝ≥0∞} (hm : ∀ j, Measurable (H j))
    (he : ∀ j, A j → ∀ r, 0 ≤ r → r ≤ 1 → r j = 1 →
      ENNReal.ofReal (response G r j b) ≤ H j (q*r)) :
    reach G 1 a b A ≤ enter G q a A H := by
  rw [reach_cut G zero_le_one,enter]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (forget b A).injective _)
  refine tsum_le_tsum fun p => ?_
  refine le_trans ?_ (arrival_delete G hq hQ a p.val.2
    (u := p.val.1) (fun i hi => ht i (p.property.2.2 i hi)) (hm _))
  exact arrival_mono G zero_le_one fun t h u v =>
    he _ p.property.1 _ h u (v _ (fun hi => p.property.2.1 _ hi p.property.1))

theorem reach_sum (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ i, i ≠ b → q i = 1)
    (T : Finset α) (F : α → I) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ j, A j → ∀ r, 0 ≤ r → r ≤ 1 → r j = 1 →
      response G r j b ≤ c * ∑ i ∈ T, response G (q*r) j (F i)) :
    (reach G 1 a b A).toReal ≤ c * ∑ i ∈ T, response G q a (F i) := by
  let R (i : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j (F i))
  let H (j : I) (r : I → ℝ) := ∑ i ∈ T, R i j r
  have hm (i : α) (j : I) : Measurable (R i j) :=
    (continuous_response G j (F i)).measurable.ennreal_ofReal
  have hh (j : I) : Measurable (H j) := Finset.measurable_sum _ fun i _ => hm i j
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc (Finset.sum_nonneg fun _ _ => response_nonneg ..))).mp
  rw [ENNReal.ofReal_toReal (reach_finite G zero_le_one), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg G q a (F i))]
  refine le_trans ?_ (mul_le_mul_right
    (Finset.sum_le_sum fun i (_ : i ∈ T) => visit_le G (a := a) (b := F i) (B := A) hq) _)
  simp_rw [visit_self G hq]
  rw [← enter_sum G T hm, ← enter_mul G _ hh]
  refine reach_enter G hq hQ ht (fun j => (hh j).const_mul _) fun j hj r hr hu hv => ?_
  have h := ENNReal.ofReal_le_ofReal (he j hj r hr hu hv)
  rw [ENNReal.ofReal_mul hc,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg G (q*r) j (F i))] at h
  exact h

theorem reach_basic (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ i, i ≠ b → q i = 1)
    (T : Finset α) (F : α → I) (ha : ∀ j, A j → j ≠ b ∧ ∃ i ∈ T, F i = j)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ j, A j → response G 1 j b ≤ c) :
    (reach G 1 a b A).toReal ≤ c * ∑ i ∈ T, response G q a (F i) := by
  refine reach_sum G hq hQ ht T F hc fun j hj r hr hu hv => ?_
  refine ((response_mono G hu j b).trans (hm _ hj)).trans (le_mul_of_one_le_right hc ?_)
  obtain ⟨hjb,i,hi,he⟩ := ha j hj
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k => response G (q*r) j (F k)) (fun _ _ => response_nonneg ..) hi)
  rw [he, response_self G (mul_nonneg hq hr),Pi.mul_apply, ht j hjb, hv,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
