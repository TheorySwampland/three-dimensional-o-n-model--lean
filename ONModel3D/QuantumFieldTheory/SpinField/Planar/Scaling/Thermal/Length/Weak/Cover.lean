module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front

/-! An overlap count for arbitrary path targets, with any finite
set of indices marking the translates through the crossing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

variable {I E α ι : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I}

theorem cover (hq : 0 ≤ q) (T : Finset α) (S : Finset ι) (A : ι → I → Prop)
    (h : ∀ w, ordinary G q a b w ≠ 0 →
      ∃ f : α → ι, Set.InjOn f T ∧ ∀ v ∈ T, f v ∈ S ∧ Height.First (A (f v)) (· ≠ b) w) :
    (T.card : ℝ) * response G q a b ≤ ∑ i ∈ S, (reach G q a b (A i)).toReal := by
  have ht : (T.card : ℝ≥0∞) * ENNReal.ofReal (response G q a b) ≤
      ∑ i ∈ S, reach G q a b (A i) := by
    unfold reach tested
    rw [← ordinary_total G hq, ← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum
      (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : ordinary G q a b w = 0
    · simp only [hw,mul_zero,Finset.sum_const_zero,le_refl]
    obtain ⟨f,hf,hs⟩ := h w hw
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum_of_injOn f hf ?_ (fun v hv => ?_) (fun _ _ _ => zero_le)
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      exact (hs v hv).1
    · rw [priorMark,ite_eq_left (hs v hv).2,one_mul]
  have hv (i : ι) (_ : i ∈ S) : reach G q a b (A i) ≠ ⊤ := reach_finite G hq
  have he := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hv) ht
  rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (response_nonneg ..), ENNReal.toReal_sum hv] at he

theorem cover_bound {c R D : ℝ} (hq : 0 ≤ q) (T : Finset α) (S : Finset ι) (A : ι → I → Prop)
    (ht : 0 < (T.card : ℝ)) (hd : (S.card : ℝ) ≤ D * T.card) (hc : 0 ≤ c) (hr : 0 ≤ R)
    (h : ∀ w, ordinary G q a b w ≠ 0 →
      ∃ f : α → ι, Set.InjOn f T ∧ ∀ v ∈ T, f v ∈ S ∧ Height.First (A (f v)) (· ≠ b) w)
    (hu : ∀ i ∈ S, (reach G q a b (A i)).toReal * c ≤ R) :
    response G q a b * c ≤ D * R := by
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (cover G hq T S A h) hc).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ hu).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd hr).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
