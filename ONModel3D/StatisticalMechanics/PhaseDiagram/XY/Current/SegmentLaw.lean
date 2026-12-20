module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Summing over orientations before averaging over the unoriented data
of a two-layer graph with the pairings at its two marks removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open MeasureTheory
open scoped Classical

/-- An orientation of each loop and same-mark segment in `R` is free.
The orientations of the connecting segments in `B` carry the divergence. -/
theorem sum_of_orientation_equiv {T R B : Type} [Fintype T] [Fintype R] [Fintype B]
    {q : ℤ} (e : T ≃ (R → Bool) × ↥(orientations B q)) (w : ℝ) :
    (∑ _t : T, w) = w * 2 ^ Fintype.card R * (orientations B q).card := by
  have hd : Fintype.card T = 2 ^ Fintype.card R * (orientations B q).card := by
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe]
  rw [Finset.sum_const,Finset.card_univ,hd,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_comm,mul_assoc]

variable {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ]

theorem integral_ratio_le (L : ι → ℕ) (hL : Measurable L) :
    Integrable (fun i => ratio (L i)) μ ∧
    (∫ i, ratio (L i) ∂μ) ≤ μ.real {i | 4 ≤ L i} := by
  let A := {i | 4 ≤ L i}
  have hm : MeasurableSet A := hL (Set.to_countable {n : ℕ | 4 ≤ n}).measurableSet
  have hb : Integrable (A.indicator (1 : ι → ℝ)) μ := (integrable_const _).indicator hm
  have h (i : ι) : ratio (L i) ≤ A.indicator (1 : ι → ℝ) i := by
    simpa [A,Set.indicator] using ratio_le_indicator (L i)
  have hi : Integrable (fun i => ratio (L i)) μ :=
    hb.mono_nonneg ((measurable_of_countable ratio).comp hL).aestronglyMeasurable
      (ae_of_all _ fun _ => ratio_nonneg _) (ae_of_all _ h)
  exact ⟨hi,(integral_mono hi hb h).trans_eq (integral_indicator_one hm)⟩

variable [MeasurableSingletonClass ι] [Countable ι] (S : ι → Type) [∀ i, Fintype (S i)]

/-- Given the atom weights in the balanced sector and the mass of either
four-charge sector, compute that mass as an expectation under the former. -/
theorem fourth_estimate (w : ι → ℝ)
    (hzero : ∀ i, μ.real {i} = w i * (orientations (S i) 0).card)
    {q : ℤ} (hq : q = 4 ∨ q = -4) {c : ℝ}
    (hfour : HasSum (fun i => w i * (orientations (S i) q).card) c) :
    c = (∫ i, ratio (Fintype.card (S i)) ∂μ) ∧ c ≤ μ.real {i | 4 ≤ Fintype.card (S i)} := by
  obtain ⟨hi,hp⟩ := integral_ratio_le μ (fun i => Fintype.card (S i)) (measurable_of_countable _)
  have hc (i) : (orientations (S i) q).card = (orientations (S i) 4).card := by
    rcases hq with rfl | rfl
    · rfl
    · exact card_neg (S i) 4
  have he : c = ∫ i, ratio (Fintype.card (S i)) ∂μ := by
    rw [← hfour.tsum_eq,integral_countable hi]
    apply tsum_congr
    intro i
    rw [hc,card_four_real,smul_eq_mul,hzero,mul_assoc]
  exact ⟨he,he.le.trans hp⟩

/-- Apply the estimate to the two actual orientation spaces over each
unoriented configuration. The same weight per choice appears on both sides. -/
theorem fourth_estimate_of_equiv (R : ι → Type) [∀ i, Fintype (R i)] (w : ι → ℝ)
    {T U : ι → Type} [∀ i, Fintype (T i)] [∀ i, Fintype (U i)]
    {q : ℤ} (hq : q = 4 ∨ q = -4)
    (e₀ : ∀ i, T i ≃ (R i → Bool) × ↥(orientations (S i) 0))
    (e₄ : ∀ i, U i ≃ (R i → Bool) × ↥(orientations (S i) q))
    (hzero : ∀ i, μ.real {i} = ∑ _t : T i, w i)
    {c : ℝ} (hfour : HasSum (fun i => ∑ _u : U i, w i) c) :
    c = (∫ i, ratio (Fintype.card (S i)) ∂μ) ∧ c ≤ μ.real {i | 4 ≤ Fintype.card (S i)} := by
  refine fourth_estimate μ S (fun i => w i * 2 ^ Fintype.card (R i)) ?_ hq ?_
  · exact fun i => (hzero i).trans (sum_of_orientation_equiv (e₀ i) (w i))
  · exact hfour.congr_fun fun i => (sum_of_orientation_equiv (e₄ i) (w i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
