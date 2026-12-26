module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Response

/-! Integrability of arbitrary measurable test coefficients follows from the weighted square budget and the positive radius cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {s t C D K : ℝ}
  {ν : Measure (Snapshot N V E)} {p k : Bool} {b : Profile N V E → Side E → ℝ}

omit [Fintype V] [Fintype E] in
theorem floor_divisor (G : Graph N V E) (p k : Bool) (ht : Small t)
    (x : Snapshot N V E) (i : Side E) : floorSize t ≤ divisor G p k t x i := by
  unfold divisor
  split
  · exact ht.floor_le
  · exact le_max_right _ _

omit [Fintype V] in
theorem square_nonneg (G : Graph N V E) (s t : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) :
    0 ≤ square G s t p k b x := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
theorem coefficient_bound (G : Graph N V E) (s : ℝ) (ht : Small t) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) (i : Side E) :
    |b (View.record G s x) i| ≤ (square G s t p k b x + 1) / floorSize t := by
  let r := divisor G p k t x i
  let y := b (View.record G s x) i
  have hr : floorSize t ≤ r := floor_divisor G p k ht x i
  have h₀ := ht.floor_pos.le.trans hr
  have h₁ : (r * y) ^ 2 ≤ square G s t p k b x :=
    Finset.single_le_sum (f := fun j => (divisor G p k t x j * b (View.record G s x) j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₂ : |r * y| ≤ (r * y) ^ 2 + 1 := by
    linarith only [sq_nonneg (|r * y| - 1), sq_abs (r * y), sq_nonneg (r * y)]
  rw [abs_mul, abs_of_nonneg h₀] at h₂
  rw [le_div_iff₀ ht.floor_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_right hr (abs_nonneg y)).trans
    (h₂.trans (add_le_add_left h₁ _))

variable [IsFiniteMeasure ν]

theorem integrable_coefficient (ht : Small t) (hb : Measurable b)
    (hi : Integrable (square G s t p k b) ν) (i : Side E) :
    Integrable (fun x => b (View.record G s x) i) ν := by
  have hm := ((measurable_pi_apply i).comp hb).comp (View.continuous_record G s).measurable
  refine (((hi.add (integrable_const 1)).div_const (floorSize t))).mono'
    hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (coefficient_bound G s ht p k b x i)

theorem integrable_offer (ht : Small t) (hb : Measurable b)
    (hi : Integrable (square G s t p k b) ν) (i : Side E) :
    Integrable (fun x => offer t b (View.record G s x) i) ν :=
  (integrable_coefficient ht hb hi i).abs.const_mul _

theorem integrable_paid (hs : 0 < s) (ht : Small t) (hb : Measurable b)
    (hi : Integrable (square G s t p k b) ν) :
    Integrable (paid G s t p k b) ν :=
  (View.projects G hs).integrable_payment _
    (measurable_offer _ hb) (integrable_offer ht hb hi)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
