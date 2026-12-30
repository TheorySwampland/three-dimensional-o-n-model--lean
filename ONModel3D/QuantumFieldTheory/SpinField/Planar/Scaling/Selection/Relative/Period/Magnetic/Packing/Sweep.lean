module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Update
public import Mathlib.Data.Finset.Max

/-! Charge every point only for contacts with earlier labels.
Integrating in reverse order leaves the earlier factors unchanged.
This works for both the grid and the continuous sampling law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Finset Function
open scoped ENNReal

variable {I X : Type} [Fintype I] [LinearOrder I] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q : X → X → ℝ} {B : ℝ≥0∞}

open QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation (lintegral_update)

def sweep (Q : X → X → ℝ) (x : I → X) (i : I) : ℝ :=
  1 + ∑ j ∈ univ.filter (· < i), Q (x i) (x j)

omit [MeasurableSpace X] in
theorem one_le_sweep (hq : ∀ x y, 0 ≤ Q x y) (x : I → X) (i : I) :
    1 ≤ sweep Q x i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => hq _ _)

theorem measurable_sweep (hm : Measurable (uncurry Q)) (i : I) :
    Measurable fun x => sweep Q x i :=
  measurable_const.add (Finset.measurable_sum _ fun j _ =>
    hm.comp (f := fun x : I → X => (x i,x j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))

omit [MeasurableSpace X] in
private theorem earlier (x : I → X) {i j : I} (h : j < i) (z : X) :
    sweep Q (update x i z) j = sweep Q x j := by
  rw [sweep,sweep,update_of_ne h.ne]
  refine congrArg (1 + ·) (sum_congr rfl fun l hl => ?_)
  rw [update_of_ne ((mem_filter.mp hl).2.trans h).ne]

private theorem one_site (hq : ∀ x y, 0 ≤ Q x y) (hm : Measurable (uncurry Q))
    (hB : ∀ y, (∫⁻ z, ENNReal.ofReal (Q z y) ∂μ) ≤ B) (x : I → X) (i : I) :
    (∫⁻ z, ENNReal.ofReal (sweep Q (update x i z) i) ∂μ) ≤ 1 + Fintype.card I * B := by
  let s := univ.filter (· < i)
  have he (z) : ENNReal.ofReal (sweep Q (update x i z) i) =
      1 + ∑ j ∈ s, ENNReal.ofReal (Q z (x j)) := by
    rw [sweep,update_self,ENNReal.ofReal_add zero_le_one (sum_nonneg fun _ _ => hq _ _),
      ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hq _ _)]
    refine congrArg (1 + ·) (sum_congr rfl fun j hj => ?_)
    rw [update_of_ne (mem_filter.mp hj).2.ne]
  have hmeas (j : I) : Measurable (fun z => ENNReal.ofReal (Q z (x j))) :=
    (hm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_finsetSum _ (fun j _ => hmeas j)]
  have hcard : (s.card : ℝ≥0∞) ≤ Fintype.card I := Nat.cast_le.mpr (card_le_univ _)
  exact add_le_add le_rfl ((sum_le_card_nsmul _ _ _ (fun j _ => hB (x j))).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_left hcard B))

theorem sweep_bound (hq : ∀ x y, 0 ≤ Q x y) (hm : Measurable (uncurry Q))
    (hB : ∀ y, (∫⁻ z, ENNReal.ofReal (Q z y) ∂μ) ≤ B) (s : Finset I) :
    (∫⁻ x : I → X, ENNReal.ofReal (∏ i ∈ s, sweep Q x i) ∂Measure.pi (fun _ => μ)) ≤
      (1 + Fintype.card I * B)^s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
    have hf (t : Finset I) : Measurable (fun x => ENNReal.ofReal (∏ j ∈ t, sweep Q x j)) :=
      (Finset.measurable_prod _ fun j _ => measurable_sweep hm j).ennreal_ofReal
    rw [lintegral_update (fun _ => μ) i (hf _),card_insert_of_notMem hn,pow_succ']
    refine le_trans ?_ (mul_le_mul_right ih _)
    rw [← lintegral_const_mul _ (hf s)]
    refine lintegral_mono fun x => ?_
    have he (z : X) : ENNReal.ofReal (∏ j ∈ insert i s, sweep Q (update x i z) j) =
        ENNReal.ofReal (sweep Q (update x i z) i) * ENNReal.ofReal (∏ j ∈ s, sweep Q x j) := by
      have hp : ∏ j ∈ s, sweep Q (update x i z) j = ∏ j ∈ s, sweep Q x j :=
        prod_congr rfl fun j hj => earlier x (hi j hj) z
      rw [prod_insert hn,hp,ENNReal.ofReal_mul (zero_le_one.trans (one_le_sweep hq _ _))]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left (one_site hq hm hB x i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
