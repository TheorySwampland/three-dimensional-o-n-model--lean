module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Shield
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Ahead

/-! The two outside stopping conditions, positive/single.md (3). The first checks the
posterior and the second charges the extra signal before taking each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report
open scoped Classical

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)
  {G : Record K → Ω → ℝ}

include hq in
theorem mean_cond (k : ℕ) (F : Record K → Ω → ℝ) :
    P.mean q μ (P.cond q μ k F) = P.total q μ F := by
  rw [Protocol.mean,P.total_eq hq _ default,P.cond_cond hq (Nat.zero_le k),← P.total_eq hq]

include hq in
theorem hit_le (hG : ∀ ξ ω, 0 ≤ G ξ ω) (t : ℝ) :
    t * P.mean q μ (fun ξ => if ∃ k ≤ K, t ≤ P.cond q μ k G ξ then 1 else 0) ≤
      P.total q μ G := by
  have hw := P.law_nonneg hq (G := fun _ _ => 1) fun _ _ => zero_le_one
  have hm (k : ℕ) (hk : k ≤ K) (ξ : Record K) :
      ∑ η ∈ block k ξ, P.law q μ (fun _ _ => 1) η * P.cond q μ k G η =
        ∑ η ∈ block k ξ, P.law q μ (fun _ _ => 1) η * P.cond q μ K G η := by
    rw [P.sum_law_mul hq,P.sum_law_mul hq]
    simp only [one_mul,P.cond_cond hq le_rfl,P.cond_cond hq hk]
  have h₁ := Screen.weak_maximal (t := t) hw (fun _ => P.cond_nonneg hq hG)
    (fun k => P.known_cond (q := q) (μ := μ) (k := k) (Φ := G)) hm
  rw [← mean_cond (P := P) hq K,P.mean_law,P.mean_law]
  simpa only [sum_filter,mul_ite,mul_one,mul_zero] using h₁

/-- The conditional energy of the extra signal, before dividing by the kept mass. -/
def charge (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (i : Fin K) (ξ : Record K) : ℝ :=
  P.cond q μ i.val (fun η ω => G η ω * P.keepDrift q G i η ω ^ 2) ξ

/-- The budget test includes the step that is about to be taken. -/
def Exterior (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (δ : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  7/8 ≤ P.cond q μ k G ξ ∧ (∑ i : Fin K with i.val ≤ k, charge P q μ G i ξ) ≤ δ

theorem known_exterior (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (δ : ℝ) (k : ℕ) : Known k (Exterior P q μ G δ k) := by
  intro ξ ξ' h
  simp only [Exterior,P.known_cond ξ ξ' h]
  have hc : (∑ i : Fin K with i.val ≤ k, charge P q μ G i ξ) =
      ∑ i : Fin K with i.val ≤ k, charge P q μ G i ξ' :=
    sum_congr rfl fun i hi => P.known_cond ξ ξ' (h.mono (mem_filter.mp hi).2)
  rw [hc]

include h hq in
theorem charge_nonneg (i : Fin K) (ξ : Record K) : 0 ≤ charge P q μ (g K) i ξ :=
  P.cond_nonneg hq fun η ω => mul_nonneg (indicator_mem (h.indicator K) η ω).1 (sq_nonneg _)

include h hq in
theorem mean_charge : P.mean q μ (fun ξ => ∑ i, charge P q μ (g K) i ξ) ≤
    2 * P.total q μ (fun ξ ω => 1 - g K ξ ω) := by
  rw [P.mean_finset_sum]
  rw [sum_congr rfl (fun (i : Fin K) (_ : i ∈ univ) => show P.mean q μ
    (charge P q μ (g K) i) = _ from mean_cond (P := P) hq i.val
      (fun ξ ω => g K ξ ω * P.keepDrift q (g K) i ξ ω ^ 2))]
  have hg := indicator_mem (h.indicator K)
  have hd := P.keep_drift (G := g K) hq (fun ξ => (h.measurable K ξ).aestronglyMeasurable)
    (fun ξ ω => (hg ξ ω).1) (fun ξ ω => (hg ξ ω).2)
  refine hd.trans ?_
  have h₀ : 0 ≤ P.total q μ (g K) := by
    rw [P.total_eq hq _ default]
    exact P.cond_nonneg hq fun ξ ω => (hg ξ ω).1
  have h₁ := keep_total_add h hq
  rcases h₀.eq_or_lt with ht | ht
  · rw [← ht] at h₁ ⊢
    linarith
  · have h₂ := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht.le
    rw [mul_sub,mul_one_div_cancel ht.ne',mul_one] at h₃
    linarith

include h hq in
/-- Either outer condition can fail at any time. Both failure probabilities are paid
by the lost mass, uniformly in the number of reports. -/
theorem exterior_loss {δ : ℝ} (hδ : 0 < δ) :
    P.mean q μ (fun ξ => if ∃ k ≤ K, ¬ Exterior P q μ (g K) δ k ξ then 1 else 0) ≤
      (8 + 2/δ) * P.total q μ (fun ξ ω => 1 - g K ξ ω) := by
  let F := fun ξ ω => 1 - g K ξ ω
  let fail := fun ξ => if ∃ k ≤ K, 1/8 ≤ P.cond q μ k F ξ then (1:ℝ) else 0
  let used := fun ξ => ∑ i, charge P q μ (g K) i ξ
  have hf : P.mean q μ fail ≤ 8 * P.total q μ F := by
    have h₁ := hit_le (P := P) hq (G := F) (fun ξ ω =>
      sub_nonneg.mpr (indicator_mem (h.indicator K) ξ ω).2) (1/8)
    change 1/8 * P.mean q μ fail ≤ P.total q μ F at h₁
    linarith
  have hu : P.mean q μ used ≤ 2 * P.total q μ F := mean_charge h hq
  refine (P.mean_le_mean (Y := fun ξ => fail ξ + δ⁻¹ * used ξ) hq fun ξ => ?_).trans ?_
  · have h₀ : 0 ≤ used ξ := sum_nonneg fun i _ => charge_nonneg h hq i ξ
    have h₁ : 0 ≤ fail ξ := by simp only [fail]; split_ifs <;> norm_num
    split_ifs with he
    · obtain ⟨k,hk,he⟩ := he
      by_cases h₂ : 7/8 ≤ P.cond q μ k (g K) ξ
      · have h₃ := lt_of_not_ge (fun h₃ => he ⟨h₂,h₃⟩)
        have h₄ : δ ≤ used ξ := h₃.le.trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun i _ _ => charge_nonneg h hq i ξ)
        have h₅ : 1 ≤ δ⁻¹ * used ξ := by rw [← div_eq_inv_mul,one_le_div hδ]; exact h₄
        linarith
      · have h₃ : 1/8 ≤ P.cond q μ k F ξ := by
          unfold F
          rw [P.cond_sub hq (fun _ => integrable_const 1)
            (indicator_integrable (h.indicator K) (h.measurable K)),P.cond_const hq]
          linarith
        have h₄ : fail ξ = 1 := ite_eq_left ⟨k,hk,h₃⟩
        rw [h₄]
        exact le_add_of_nonneg_right (by positivity)
    · positivity
  · rw [P.mean_add_mean,P.mean_const_mul]
    refine (add_le_add hf (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
    change _ = _ * P.total q μ F
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
