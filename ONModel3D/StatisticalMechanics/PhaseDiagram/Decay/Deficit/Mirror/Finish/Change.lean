module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Clip

/-! Distributing the clipping error over a disjoint family of moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish

open Finset

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {A B : Finset (Finset ι)} {D : Finset ι}

open Cumulant (Tame Mom Size clip mean_prod)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : ι → Ω → ℝ} {H : ι → ℝ} {d k : ℕ} {τ : ℝ}

theorem abs_prod_change {I : Type} [DecidableEq I] (U : Finset I) {F G h e : I → ℝ}
    (hF : ∀ i ∈ U, |F i| ≤ h i) (hG : ∀ i ∈ U, |G i| ≤ h i) (he : ∀ i ∈ U, 0 ≤ e i)
    (hfg : ∀ i ∈ U, |F i-G i| ≤ e i * h i) :
    |∏ i ∈ U, F i - ∏ i ∈ U, G i| ≤ (∑ i ∈ U, e i) * ∏ i ∈ U, h i := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    have ht := ih (fun i hi => hF i (mem_insert_of_mem hi))
      (fun i hi => hG i (mem_insert_of_mem hi)) (fun i hi => he i (mem_insert_of_mem hi))
        fun i hi => hfg i (mem_insert_of_mem hi)
    have hh : 0 ≤ h a := (abs_nonneg _).trans (hF a (mem_insert_self _ _))
    have hp : |∏ i ∈ U, G i| ≤ ∏ i ∈ U, h i := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hG i (mem_insert_of_mem hi)
    rw [prod_insert ha,prod_insert ha,sum_insert ha,prod_insert ha,
      show F a * ∏ i ∈ U, F i - G a * ∏ i ∈ U, G i =
        F a * ((∏ i ∈ U, F i) - ∏ i ∈ U, G i) + (F a - G a) * ∏ i ∈ U, G i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hF a (mem_insert_self _ _)) ht (abs_nonneg _) hh)
      (mul_le_mul (hfg a (mem_insert_self _ _)) hp (abs_nonneg _)
        (mul_nonneg (he _ (mem_insert_self _ _)) hh))).trans_eq ?_
    ring

theorem Regular.product_change (h : Regular μ G H (active A)) (ha : Pieces A)
    (hd : 2 ≤ d) (hc : #(active A) ≤ d) (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ) :
    |(∏ C ∈ A, moment μ G C) - ∏ C ∈ A, moment μ (bounded τ H G) C| ≤
      (#(active A):ℝ) * tail k * ∏ i ∈ active A, d * H i := by
  have hl (C) (hC : C ∈ A) := (card_le_card (subset_active hC)).trans hc
  have h' := h.cap (le_trans (by positivity) hτ)
  have ht := tail_pos k
  refine (abs_prod_change A
    (fun C hC => (h.subset (subset_active hC)).abs_moment hd (hl C hC))
    (fun C hC => (h'.subset (subset_active hC)).abs_moment hd (hl C hC))
    (e := fun C => #C * tail k) (fun _ _ => by positivity)
    (fun C hC => (h.subset (subset_active hC)).change hd (hl C hC) hτ)).trans_eq ?_
  rw [ha.prod, ha.card, Nat.cast_sum, ← sum_mul]

variable {𝒰 : Type} [Fintype 𝒰] {w : 𝒰 → ℝ} {F : 𝒰 → ι → Ω → ℝ}

theorem total_change (h : ∀ u, Regular μ (F u) H (active A)) (ha : Pieces A)
    (hd : 2 ≤ d) (hc : #(active A) ≤ d) (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ) :
    |(∑ u, w u * ∏ C ∈ A, moment μ (F u) C) -
      ∑ u, w u * ∏ C ∈ A, moment μ (bounded τ H (F u)) C| ≤
      (∑ u, |w u|) * (#(active A) * tail k * ∏ i ∈ active A, d * H i) := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left ((h u).product_change ha hd hc hτ) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish
end
