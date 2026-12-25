module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Step
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The laws of the records, with and without a kept event, as weights on the tree. The
inequalities for martingales on the tree apply to the innovations of a protocol, in the
prior law and in the kept law. See non-gaussianity/positive/change.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω E : Type} {K k : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {G : Record K → Ω → ℝ} {ξ : Record K} {X : Record K → ℝ}

/-- The weight of a record together with the reading `G`. For `G = 1` it is the law of the
records, for a kept event its joint law. -/
def Protocol.law (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (ξ : Record K) : ℝ := (∫ ω, G ξ ω * P.like q K ξ ω ∂μ) / 2 ^ K

theorem Protocol.total_law (X : Record K → ℝ) :
    P.total q μ (fun ξ ω => G ξ ω * X ξ) = ∑ ξ, P.law q μ G ξ * X ξ := by
  rw [Protocol.total, Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h (ω : Ω) : G ξ ω * X ξ * P.like q K ξ ω = X ξ * (G ξ ω * P.like q K ξ ω) := by ring
  simp only [h]
  rw [integral_const_mul, Protocol.law]
  ring

theorem Protocol.mean_law (X : Record K → ℝ) :
    P.mean q μ X = ∑ ξ, P.law q μ (fun _ _ => 1) ξ * X ξ := by
  rw [← P.total_law, Protocol.mean]
  simp only [one_mul]

theorem Protocol.law_nonneg (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω) (ξ : Record K) :
    0 ≤ P.law q μ G ξ := div_nonneg (integral_nonneg fun ω =>
  mul_nonneg (hG ξ ω) (P.like_pos hq K ξ ω).le) (by positivity)

/-- Differences of tables, from the entries. -/
theorem difference_table {ι : Type} [Fintype ι] {w : Record K → ℝ}
    {d : Fin K → Record K → EuclideanSpace ℝ ι}
    (h : ∀ a, Difference w fun i ξ => d i ξ a) : Difference w d := by
  refine ⟨fun i ξ ξ' hs => ?_, fun i ξ => ?_⟩
  · ext a
    exact (h a).known i ξ ξ' hs
  · ext a
    simpa using (h a).centred i ξ

/-- A kept event of conditional mass zero is negligible for every reading. -/
theorem Protocol.cond_eq_zero (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω)
    (hG' : ∀ ξ, Integrable (G ξ) μ) (hp : ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' ≠ 0)
    (h : P.cond q μ k G ξ = 0) (Φ : Record K → Ω → ℝ) :
    P.cond q μ k (fun ξ ω => G ξ ω * Φ ξ ω) ξ = 0 := by
  have h0 (ξ : Record K) (ω : Ω) : 0 ≤ G ξ ω * P.like q K ξ ω :=
    mul_nonneg (hG ξ ω) (P.like_pos hq K ξ ω).le
  rw [P.cond_eq, div_eq_zero_iff, or_iff_left hp,
    Finset.sum_eq_zero_iff_of_nonneg fun ξ' _ => integral_nonneg (h0 ξ')] at h
  rw [P.cond_eq, div_eq_zero_iff, or_iff_left hp]
  refine Finset.sum_eq_zero fun ξ' h' => integral_eq_zero_of_ae ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (h0 ξ')
    (P.integrable_mul hq K ξ' (hG' ξ'))).mp (h ξ' h')
  filter_upwards [h1] with ω hω
  have h2 : G ξ' ω = 0 := (mul_eq_zero.mp hω).resolve_right (P.like_pos hq K ξ' ω).ne'
  simp [h2]

variable [IsProbabilityMeasure μ]

/-- A sum over a block in the joint law is a conditional mean times the mass of the block. -/
theorem Protocol.sum_law_mul (hq : Regular q μ) (k : ℕ) (X : Record K → ℝ) (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, P.law q μ G ξ' * X ξ' = P.cond q μ k (fun ξ ω => G ξ ω * X ξ) ξ *
      ∑ ξ' ∈ block k ξ, P.law q μ (fun _ _ => 1) ξ' := by
  have h1 : ∑ ξ' ∈ block k ξ, P.law q μ (fun _ _ => 1) ξ' =
      (∑ ξ' ∈ block k ξ, P.mass q μ K ξ') / 2 ^ K := by
    simp only [Protocol.law, Protocol.mass, one_mul, Finset.sum_div]
  rw [h1, P.cond_eq, mul_div_assoc', div_mul_cancel₀ _ (P.sum_mass_pos hq k ξ).ne',
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  have h2 (ω : Ω) : G ξ' ω * X ξ' * P.like q K ξ' ω = X ξ' * (G ξ' ω * P.like q K ξ' ω) := by
    ring
  simp only [h2]
  rw [integral_const_mul, Protocol.law]
  ring

/-- Innovations with the conditional mean zero are martingale differences. -/
theorem Protocol.difference (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω)
    {d : Fin K → Record K → ℝ} (hd : ∀ i : Fin K, Known (i.val + 1) (d i))
    (h : ∀ (i : Fin K) ξ, P.kept q μ G i.val (fun ξ _ => d i ξ) ξ = 0) :
    Difference (P.law q μ G) d := by
  refine ⟨hd, fun i ξ => ?_⟩
  simp only [smul_eq_mul]
  have h1 := P.sum_law_mul (G := G) hq i.val (d i) ξ
  have h2 := P.sum_law_mul (G := G) hq i.val (fun _ => 1) ξ
  simp only [mul_one] at h2
  rcases div_eq_zero_iff.mp (h i ξ) with h3 | h3
  · rw [h1, h3, zero_mul]
  · have h4 : ∑ ξ' ∈ block i.val ξ, P.law q μ G ξ' = 0 := by
      rw [h2]
      exact mul_eq_zero_of_left h3 _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun ξ' _ => P.law_nonneg hq hG ξ'] at h4
    exact Finset.sum_eq_zero fun ξ' h' => by rw [h4 ξ' h', zero_mul]

/-- The kept posterior means of a reading are a martingale in the kept law. -/
theorem Protocol.kept_difference (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω)
    (hG' : ∀ ξ, Integrable (G ξ) μ) (Φ : Record K → Ω → ℝ) : Difference (P.law q μ G) fun i ξ =>
      P.kept q μ G (i.val+1) Φ ξ - P.kept q μ G i.val Φ ξ := by
  have hk (k : ℕ) : Known k (P.kept q μ G k Φ) := fun ξ ξ' h => by
    simp only [Protocol.kept, P.known_cond ξ ξ' h]
  refine P.difference hq hG (fun i => (hk _).comp₂ ((hk _).mono (Nat.le_succ _)) (· - ·))
    fun i ξ => ?_
  have hm {l : ℕ} (hl : i.val ≤ l) : P.cond q μ i.val
      (fun ξ ω => G ξ ω * P.kept q μ G l Φ ξ) ξ = P.cond q μ i.val
        (fun ξ ω => G ξ ω * Φ ξ ω) ξ := by
    have h1 := P.cond_tower (k := i.val) (Φ := G) (ξ := ξ) hq hl (hk l)
    simp only [mul_comm (G _ _) (P.kept q μ G l Φ _)]
    rw [← h1, ← P.cond_cond (Φ := fun ξ ω => G ξ ω * Φ ξ ω) hq hl]
    refine P.cond_congr fun η _ _ => ?_
    by_cases h2 : P.cond q μ l G η = 0
    · rw [h2, mul_zero, P.cond_eq_zero hq hG hG' (P.sum_mass_pos hq l η).ne' h2]
    · exact div_mul_cancel₀ _ h2
  rw [Protocol.kept, div_eq_zero_iff]
  refine Or.inl ?_
  simp only [mul_sub]
  rw [P.cond_sub hq (fun ξ => (hG' ξ).mul_const _) (fun ξ => (hG' ξ).mul_const _),
    hm (Nat.le_succ _), hm le_rfl, sub_self]

/-- The posterior means of a reading are a martingale in the law of the records. -/
theorem Protocol.cond_difference (hq : Regular q μ) (Φ : Record K → Ω → ℝ) :
    Difference (P.law q μ fun _ _ => 1) fun i ξ =>
      P.cond q μ (i.val+1) Φ ξ - P.cond q μ i.val Φ ξ := by
  have h := P.kept_difference hq (G := fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => integrable_const 1) Φ
  simpa only [Protocol.kept, one_mul, P.cond_const hq, div_one] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
