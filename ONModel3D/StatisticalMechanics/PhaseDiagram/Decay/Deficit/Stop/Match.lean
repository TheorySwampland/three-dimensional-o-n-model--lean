module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Event
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Kept

/-! The means of the walk of the kept law in terms of the reports: the centres, the comparison with
a test, and the losses, positive/companion.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset MeasureTheory

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {I : Type} {pass : I → Record K → Ω → ℝ} {g : ℕ → Record K → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem indicator_mem {f : Record K → Ω → ℝ} (h : ∀ ξ ω, f ξ ω = 0 ∨ f ξ ω = 1) (ξ : Record K) (ω : Ω) :
    0 ≤ f ξ ω ∧ f ξ ω ≤ 1 := by
  rcases h ξ ω with k | k <;> rw [k] <;> norm_num

theorem indicator_integrable {f : Record K → Ω → ℝ} (h : ∀ ξ ω, f ξ ω = 0 ∨ f ξ ω = 1)
    (hm : ∀ ξ, Measurable (f ξ)) (ξ : Record K) : Integrable (f ξ) μ :=
  Integrable.of_bound (hm ξ).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (indicator_mem h ξ ω).1]
    exact (indicator_mem h ξ ω).2)

/-- The walk of the kept law. -/
def Keeping.walk (h : Keeping P q pass g) (hq : Regular q μ) : Ladder.Walk μ K :=
  P.walk hq (G := g K) (fun ξ ω => (indicator_mem (h.indicator K) ξ ω).1)
    (fun ξ => indicator_integrable (h.indicator K) (h.measurable K) ξ) (fun k => g (min k K))
    (fun k ω => (h.known (min k K) ω).mono (min_le_left _ _))
    (fun k ξ => indicator_integrable (h.indicator (min k K)) (h.measurable (min k K)) ξ)
    (fun k ξ ω => h.anti _ _ ξ ω (min_le_min_right K (Nat.le_succ k)))
    fun k ξ ω => h.anti _ _ ξ ω (min_le_right k K)

/-- The weight of a conditional mean. -/
def Protocol.mark (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (Φ : Record K → Ω → ℝ)
    (ξ : Record K) (ω : Ω) : ℝ :=
  (∑ ξ' ∈ block k ξ, Φ ξ' ω * P.like q K ξ' ω) / ∑ ξ' ∈ block k ξ, P.mass q μ K ξ'

omit [IsProbabilityMeasure μ] in
theorem cond_mark (hq : Regular q μ) (k : ℕ) {Φ : Record K → Ω → ℝ} (hΦ : ∀ ξ, Integrable (Φ ξ) μ)
    {F : Ω → ℝ} (hF : Ladder.Walk.Tame μ F) (ξ : Record K) :
    P.cond q μ k (fun ξ ω => Φ ξ ω * F ω) ξ = ∫ ω, P.mark q μ k Φ ξ ω * F ω ∂μ := by
  have hi (ξ' : Record K) : Integrable (fun ω => Φ ξ' ω * F ω) μ := hF.integrable (hΦ ξ')
  rw [P.cond_eq,← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (hi ξ'),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Protocol.mark]
  rw [div_mul_eq_mul_div,sum_mul]
  exact congrArg (· / _) (sum_congr rfl fun ξ' _ => by ring)

omit [IsProbabilityMeasure μ] in
theorem mark_integrable (hq : Regular q μ) (k : ℕ) {Φ : Record K → Ω → ℝ}
    (hΦ : ∀ ξ, Integrable (Φ ξ) μ) (ξ : Record K) : Integrable (P.mark q μ k Φ ξ) μ :=
  (integrable_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (hΦ ξ')).div_const _

variable (h : Keeping P q pass g) (hq : Regular q μ)

/-- The posterior mass of the walk. -/
theorem keep_mass (k : ℕ) (ξ : Record K) : (h.walk hq).mass k ξ =
    P.cond q μ k (g K) ξ * ((∑ ξ' ∈ block k ξ, P.mass q μ K ξ') / #(block k ξ)) := by
  have h₁ := P.integral_part (F := fun _ => 1) hq
    (fun ξ => indicator_integrable (μ := μ) (h.indicator K) (h.measurable K) ξ)
    aestronglyMeasurable_const (fun _ => (abs_one).le) k ξ
  simp only [mul_one] at h₁
  have h₂ : (∑ ξ' ∈ block k ξ, P.mass q μ K ξ') ≠ 0 :=
    (P.sum_mass_pos hq k ξ).ne'
  change (∫ ω, P.part q (g K) k ξ ω ∂μ) = _
  rw [h₁,P.cond_eq]
  field_simp

/-- The centres of the walk are the kept means. -/
theorem keep_mean (k : ℕ) (ξ : Record K) {F : Ω → ℝ} (hF : Ladder.Walk.Tame μ F) :
    (h.walk hq).mean k ξ F = P.kept q μ (g K) k (fun _ => F) ξ := by
  obtain ⟨hF,b,hb⟩ := hF
  exact P.walk_mean hq _ _ _ _ _ _ hF hb
    (P.sum_mass_pos hq k ξ).ne'

/-- The larger weight of the walk lies below a multiple of the weight of each test. -/
theorem shadow_le (b : I) (hp : ∀ b ξ ω, 0 ≤ pass b ξ ω) {k : ℕ} (hk : k ≤ K) (ξ : Record K)
    (hc : 1/2 ≤ P.cond q μ k (g K) ξ) (ω : Ω) :
    (h.walk hq).shadow k ξ ω / (h.walk hq).mass k ξ ≤ 4 * P.mark q μ k (pass b) ξ ω := by
  let s := ∑ ξ' ∈ block k ξ, P.like q K ξ' ω
  let S := ∑ ξ' ∈ block k ξ, P.mass q μ K ξ'
  let n : ℝ := #(block k ξ)
  have hself : ξ ∈ block k ξ := mem_block.mpr (Same.refl k ξ)
  have hs : 0 < s := sum_pos (fun ξ' _ => P.like_pos hq K ξ' ω) ⟨ξ,hself⟩
  have hS : 0 < S := sum_pos (fun ξ' _ => P.mass_pos hq K ξ') ⟨ξ,hself⟩
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨ξ,hself⟩)
  have h₁ : s = P.like q k ξ ω * n := by
    have h₂ := P.sum_like (q := q) (k := k) (m := k) le_rfl hk le_rfl (known_const (1:ℝ)) ξ ω
    simp only [one_mul] at h₂
    rw [show s = ∑ ξ' ∈ block k ξ, P.like q K ξ' ω from rfl,h₂,
      sum_congr rfl fun ξ' h' => P.known_like ω ξ' ξ (mem_block.mp h').symm,sum_const,nsmul_eq_mul,
      mul_comm]
  have h₂ : g k ξ ω ≤ 2 * ((∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω) / s) := h.compare b k ξ ω
  have hA : 0 ≤ ∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω :=
    sum_nonneg fun ξ' _ => mul_nonneg (hp b ξ' ω) (P.like_pos hq K ξ' ω).le
  have h₃ : (h.walk hq).shadow k ξ ω = P.like q k ξ ω * g k ξ ω := by
    change P.like q k ξ ω * g (min k K) ξ ω = _
    rw [min_eq_left hk]
  have hl := P.like_pos hq k ξ ω
  have hm : 0 < P.cond q μ k (g K) ξ * (S/n) := mul_pos (by linarith) (by positivity)
  rw [h₃,keep_mass h hq,div_le_iff₀ hm]
  have h₄ : P.like q k ξ ω * g k ξ ω ≤
      2 * (∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω) / n := by
    refine (mul_le_mul_of_nonneg_left h₂ hl.le).trans_eq ?_
    rw [h₁]
    field_simp
  refine h₄.trans ?_
  have h₅ : 4 * P.mark q μ k (pass b) ξ ω * (P.cond q μ k (g K) ξ * (S/n)) =
      4 * (∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω) / n * P.cond q μ k (g K) ξ := by
    change 4 * ((∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω) / S) * _ = _
    field_simp
  rw [h₅]
  have h₆ : 0 ≤ 4 * (∑ ξ' ∈ block k ξ, pass b ξ' ω * P.like q K ξ' ω) / n := by positivity
  have h₇ := mul_le_mul_of_nonneg_left hc h₆
  refine le_trans (le_of_eq ?_) h₇
  ring

/-- The losses of the walk are the means of the lost weight. -/
theorem keep_lost (k : Fin K) (ξ : Record K) {F : Ω → ℝ} (hF : Ladder.Walk.Tame μ F) :
    (h.walk hq).lost k ξ F = P.lossMean q μ g (g K) k F ξ := by
  have hk : k.val + 1 ≤ K := k.isLt
  have hi (k : ℕ) (ξ : Record K) : Integrable (g k ξ) μ :=
    indicator_integrable (h.indicator k) (h.measurable k) ξ
  have h₁ : P.cond q μ (k.val+1) (fun ξ' ω => (g k.val ξ' ω - g (k.val+1) ξ' ω) * F ω) ξ =
      (∫ ω, (g k.val ξ ω - g (k.val+1) ξ ω) * F ω * P.like q (k.val+1) ξ ω ∂μ) /
        P.mass q μ (k.val+1) ξ :=
    P.cond_known hq hk (fun ω => (((h.known k.val ω).mono (Nat.le_succ _)).comp₂ (h.known (k.val+1) ω)
      fun a b => (a - b) * F ω)) fun ξ' => hF.integrable ((hi k.val ξ').sub (hi (k.val+1) ξ'))
  have h₂ : (h.walk hq).mass (k.val+1) ξ = P.cond q μ (k.val+1) (g K) ξ * P.mass q μ (k.val+1) ξ := by
    have h₃ : (0:ℝ) < #(block (k.val+1) ξ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨ξ,mem_block.mpr (Same.refl _ ξ)⟩)
    rw [keep_mass h hq,P.sum_mass hq hk,mul_div_cancel_left₀ _ h₃.ne']
  rw [Protocol.lossMean,h₁,Ladder.Walk.lost,h₂,div_div,mul_comm (P.mass q μ (k.val+1) ξ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change (P.like q k.val ξ ω * g (min k.val K) ξ ω * (1 + sign (ξ k) * (P.gain k ξ * q (P.site k) ω)) -
    P.like q (k.val+1) ξ ω * g (min (k.val+1) K) ξ ω) * F ω = _
  have h₃ := P.like_succ (q := q) (ξ := ξ) (ω := ω) k
  rw [min_eq_left k.isLt.le,min_eq_left hk]
  simp only [h₃]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
