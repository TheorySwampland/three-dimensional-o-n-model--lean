module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Dual

/-! The first order dual estimate: the responses of one reading, each site at its own time,
are paid by the sum of the covariances of the signals. See the closing in
research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Record K → Ω → ℝ}

/-- The covariances of the signals in `A` stay nonnegative, also with the sites which are read. -/
structure Attractive (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (A : Finset V) :
    Prop where
  pair : ∀ x ∈ A, ∀ y ∈ A, ∀ k ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ
  site : ∀ x ∈ A, ∀ (i : Fin K) ξ, 0 ≤ P.cov q μ i.val (q x) (q (P.site i)) ξ

/-- A sum of centred signals with bounded known coefficients. -/
theorem Protocol.square_le (hq : Regular q μ) {A : Finset V} (hA : Attractive P q μ A)
    {κ : V → ℕ} (hκ : ∀ x ∈ A, k ≤ κ x) (hκ' : ∀ x ∈ A, κ x ≤ K) {s : V → Record K → ℝ}
    (hs : ∀ x, Known (κ x) (s x)) (hs' : ∀ x ξ, |s x ξ| ≤ 1) (ξ : Record K) :
    P.cond q μ k (fun ξ ω => (∑ x ∈ A, s x ξ * P.centre q μ (κ x) x ξ ω) ^ 2) ξ ≤
      ∑ x ∈ A, ∑ y ∈ A, P.cov q μ k (q x) (q y) ξ := by
  have hi (x y : V) (ξ : Record K) : Integrable (fun ω =>
      s x ξ * P.centre q μ (κ x) x ξ ω * (s y ξ * P.centre q μ (κ y) y ξ ω)) μ := by
    refine ((P.integrable_pair hq (κ x) (κ y) x y ξ).const_mul (s x ξ * s y ξ)).congr
      (ae_of_all _ fun ω => ?_)
    ring
  simp only [sq, Finset.sum_mul_sum]
  rw [P.cond_sum hq _ fun x _ ξ => integrable_finsetSum _ fun y _ => hi x y ξ]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [P.cond_sum hq _ fun y _ ξ => hi x y ξ]
  refine Finset.sum_le_sum fun y hy => ?_
  rcases le_total (κ x) (κ y) with h | h
  · exact P.pair_le hq (hκ x hx) h (hκ' y hy) (hA.pair x hx y hy)
      (fun i ξ => mul_nonneg (hA.site x hx i ξ) (hA.site y hy i ξ)) (hs x) (hs y) (hs' x)
        (hs' y) ξ
  · have h1 := P.pair_le hq (hκ y hy) h (hκ' x hx) (hA.pair y hy x hx)
      (fun i ξ => mul_nonneg (hA.site y hy i ξ) (hA.site x hx i ξ)) (hs y) (hs x) (hs' y)
        (hs' x) ξ
    rw [P.cov_comm]
    refine (P.cond_congr fun ξ' _ ω => ?_).trans_le h1
    ring

/-- The responses of a reading of the whole record, each site at its own time after the
time `k`, are paid by the covariances at the time `k`. -/
theorem Protocol.dual_mass (hq : Regular q μ) {A : Finset V} (hA : Attractive P q μ A)
    {κ : V → ℕ} (hκ : ∀ x ∈ A, k ≤ κ x) (hκ' : ∀ x ∈ A, κ x ≤ K)
    (hF : ∀ ξ, MemLp (F ξ) 2 μ) (ξ : Record K) :
    ∑ x ∈ A, P.cond q μ k (fun ξ _ => |P.response q μ (κ x) F x ξ|) ξ ≤
      Real.sqrt (P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ) *
        Real.sqrt (∑ x ∈ A, ∑ y ∈ A, P.cov q μ k (q x) (q y) ξ) := by
  have hF1 (ξ : Record K) : Integrable (F ξ) μ := (hF ξ).integrable one_le_two
  let s (x : V) (ξ : Record K) : ℝ := if 0 ≤ P.response q μ (κ x) F x ξ then 1 else -1
  have hs (x : V) : Known (κ x) (s x) :=
    P.known_response.comp fun a : ℝ => if 0 ≤ a then (1:ℝ) else -1
  have hs' (x : V) (ξ : Record K) : |s x ξ| ≤ 1 := by
    simp only [s]
    split_ifs <;> simp
  let W (ξ : Record K) (ω : Ω) : ℝ := ∑ x ∈ A, s x ξ * P.centre q μ (κ x) x ξ ω
  have hW (ξ : Record K) : AEStronglyMeasurable (W ξ) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun x _ =>
      (P.centre_measurable hq (κ x) x ξ).const_mul _
  have hW' (ξ : Record K) (ω : Ω) : |W ξ ω| ≤ ∑ x ∈ A, 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs' x ξ)).trans (P.abs_centre_le hq _ x ξ ω)
  have hFW (ξ : Record K) : Integrable (fun ω => F ξ ω * W ξ ω) μ :=
    (hF1 ξ).mul_bdd (hW ξ) (ae_of_all _ (hW' ξ))
  have hW2 (ξ : Record K) : Integrable (fun ω => W ξ ω ^ 2) μ :=
    (MemLp.of_bound (hW ξ) _ (ae_of_all _ (hW' ξ))).integrable_sq
  have h1 : ∑ x ∈ A, P.cond q μ k (fun ξ _ => |P.response q μ (κ x) F x ξ|) ξ =
      P.cond q μ k (fun ξ ω => F ξ ω * W ξ ω) ξ := by
    have h2 : (fun ξ ω => F ξ ω * W ξ ω) = fun ξ ω =>
        ∑ x ∈ A, s x ξ * (F ξ ω * P.centre q μ (κ x) x ξ ω) := by
      funext ξ ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2, P.cond_sum hq _ fun x _ ξ => (P.integrable_centre hq _ x ξ (hF1 ξ)).const_mul _]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← P.cond_tower hq (hκ x hx) (hs x)]
    refine P.cond_congr fun ξ' _ _ => ?_
    rw [← P.response_eq hq hF1]
    simp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  rw [h1, ← Real.sqrt_mul (P.cond_nonneg hq fun _ _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ((P.cond_mul_sq_le hq (fun ξ => (hF ξ).integrable_sq) hW2
    hFW).trans (mul_le_mul_of_nonneg_left (P.square_le hq hA hκ hκ' hs hs' ξ)
      (P.cond_nonneg hq fun _ _ => sq_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
