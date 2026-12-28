module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free

/-! Count all translates of a small cube that contain a marked point
of a path. Counting with multiplicity removes the need to round the
mark to a particular grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open scoped ENNReal Classical

variable {N r t B : ℕ} {z : Site} {S : Finset Site} {A : ↥(box N) → Prop}
  {E : Type} [Fintype E] (G : NonGaussian.Bridge.Graph ↥(box N) E)
  {q : ↥(box N) → ℝ} {a b : ↥(box N)}

theorem cover (hq : 0 ≤ q)
    (h : ∀ w, ordinary G q a b w ≠ 0 → (∃ x ∈ w, A x) →
      ∃ y ∈ w, ∀ v ∈ box r, y.val-z-v ∈ S) :
    ((box r).card : ℝ) * (visit G q a b A).toReal ≤
      ∑ u ∈ S, (visit G q a b (cube (z+u) r)).toReal := by
  have ht : ((box r).card : ℝ≥0∞) * visit G q a b A ≤
      ∑ u ∈ S, visit G q a b (cube (z+u) r) := by
    unfold visit tested
    rw [← ENNReal.tsum_mul_left,← Summable.tsum_finsetSum
      (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : ordinary G q a b w = 0
    · simp only [hw,mul_zero,Finset.sum_const_zero,le_refl]
    by_cases hh : ∃ x ∈ w, A x
    · obtain ⟨y,hy,hs⟩ := h w hw hh
      rw [mark,ite_eq_left hh,one_mul,← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_le_sum_of_injOn (fun v => y.val-z-v)
        (fun _ _ _ _ hv => sub_right_inj.mp hv) ?_ (fun v hv => ?_) (fun _ _ _ => zero_le)
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        exact hs v hv
      · have hm : cube (z + (y.val-z-v)) r y := by
          rw [cube,show y.val - (z + (y.val-z-v)) = v by abel]
          exact hv
        rw [mark,ite_eq_left (show ∃ j ∈ w, cube (z + (y.val-z-v)) r j from ⟨y,hy,hm⟩),one_mul]
    · rw [mark,ite_eq_right hh,zero_mul,mul_zero]
      exact zero_le
  have hv (u : Site) (_ : u ∈ S) : visit G q a b (cube (z+u) r) ≠ ⊤ := visit_finite G hq
  have he := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hv) ht
  rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_sum hv] at he

theorem volume (hB : 1 ≤ B) (ht : t ≤ B*r) :
    ((box t).card : ℝ) ≤ (B:ℝ)^3 * (box r).card := by
  rw [Pressure.box_card, Pressure.box_card]
  exact_mod_cast (show (2*t+1)^3 ≤ B^3*(2*r+1)^3 by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [Nat.mul_add,Nat.mul_one,mul_left_comm B 2]; omega) 3)

theorem sum_bound {K V : ℝ} (hB : 1 ≤ B) (ht : t ≤ B*r) (hS : S ⊆ box t)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hq : 0 ≤ q)
    (h : ∀ w, ordinary G q a b w ≠ 0 → (∃ x ∈ w, A x) →
      ∃ y ∈ w, ∀ v ∈ box r, y.val-z-v ∈ S)
    (hu : ∀ u ∈ S, (visit G q a b (cube (z+u) r)).toReal * K ≤ V) :
    (visit G q a b A).toReal * K ≤ (B:ℝ)^3 * V := by
  have hr : 0 < ((box r).card : ℝ) := by rw [Pressure.box_card]; positivity
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (cover G hq h) hK).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ hu).trans ?_
  rw [nsmul_eq_mul]
  have hs := (Nat.cast_le.mpr (Finset.card_le_card hS)).trans (volume hB ht)
  exact (mul_le_mul_of_nonneg_right hs hV).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
