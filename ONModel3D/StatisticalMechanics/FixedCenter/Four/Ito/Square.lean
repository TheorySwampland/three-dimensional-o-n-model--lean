module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Moment
import Mathlib.Tactic

/-! Second-moment estimates for finite sums. The factor from Cauchy–Schwarz
will be unnecessary for the centered increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open MeasureTheory Finset

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {B C : ℝ}

structure SecondMoment (μ : Measure Ω) (f : Ω → ℝ) (B : ℝ) : Prop where
  mem : MemLp f 2 μ
  le : (∫ x, (f x) ^ 2 ∂μ) ≤ B

theorem sum_square_le (s : Finset I) (u : I → ℝ) :
    (∑ i ∈ s, u i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, u i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) u

namespace SecondMoment

theorem mono (hf : SecondMoment μ f B) (h : B ≤ C) : SecondMoment μ f C :=
  ⟨hf.mem, hf.le.trans h⟩

theorem of_sq_le (hf : Measurable f) (hg : Integrable g μ) (h : ∀ x, f x ^ 2 ≤ g x)
    (hi : (∫ x, g x ∂μ) ≤ B) : SecondMoment μ f B := by
  have he : Integrable (fun x => f x ^ 2) μ :=
    hg.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h x)
  exact ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr he,
    (integral_mono he hg h).trans hi⟩

theorem add (hf : SecondMoment μ f B) (hg : SecondMoment μ g C) :
    SecondMoment μ (fun x => f x + g x) (2 * (B + C)) := by
  have hi : Integrable (fun x => f x ^ 2 + g x ^ 2) μ :=
    hf.mem.integrable_sq.add hg.mem.integrable_sq
  refine ⟨hf.mem.add hg.mem, (integral_mono (hf.mem.add hg.mem).integrable_sq
    (hi.const_mul 2) (fun x => ?_)).trans ?_⟩
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  rw [integral_const_mul, integral_add hf.mem.integrable_sq hg.mem.integrable_sq]
  exact mul_le_mul_of_nonneg_left (add_le_add hf.le hg.le) two_pos.le

theorem neg (hf : SecondMoment μ f B) : SecondMoment μ (fun x => -f x) B :=
  ⟨hf.mem.neg, by simpa using hf.le⟩

theorem sub (hf : SecondMoment μ f B) (hg : SecondMoment μ g C) :
    SecondMoment μ (fun x => f x - g x) (2 * (B + C)) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {s : Finset I} {u : I → Ω → ℝ} (h : ∀ i ∈ s, SecondMoment μ (u i) B) :
    SecondMoment μ (fun x => ∑ i ∈ s, u i x) ((s.card : ℝ) ^ 2 * B) := by
  have hi := memLp_finsetSum s (fun i hi => (h i hi).mem)
  have hs (i) (hi : i ∈ s) := (h i hi).mem.integrable_sq
  have he : Integrable (fun x => ∑ i ∈ s, (u i x) ^ 2) μ :=
    integrable_finsetSum _ hs
  refine ⟨hi, (integral_mono hi.integrable_sq (he.const_mul (s.card : ℝ))
    (fun x => sum_square_le s (fun i => u i x))).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hs, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum fun i hi => (h i hi).le).trans_eq (by simp)

end SecondMoment

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
