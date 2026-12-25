module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Budget
public import Mathlib.MeasureTheory.Function.L2Space

/-! The dual reading of the clocks, non-gaussianity/positive/active.md (2), in the first
order form used in the closing: every site has its own time, and the reading may use the
whole record. The proof takes signs which are known at these times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {F : Record K → Ω → ℝ} {x y : V}

/-- The signal at `x` centred at the time `k`. -/
def Protocol.centre (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (x : V)
    (ξ : Record K) (ω : Ω) : ℝ := q x ω - P.cond q μ k (fun _ => q x) ξ

/-- The response at the site `x` of a reading of the whole record. -/
def Protocol.response (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (F : Record K → Ω → ℝ) (x : V) (ξ : Record K) : ℝ :=
  P.cond q μ k (fun ξ ω => F ξ ω * q x ω) ξ - P.cond q μ k F ξ * P.cond q μ k (fun _ => q x) ξ

theorem Protocol.known_centre (k : ℕ) (x : V) (ω : Ω) :
    Known k fun ξ => P.centre q μ k x ξ ω := fun ξ ξ' h => by
  simp only [Protocol.centre, P.known_cond ξ ξ' h]

theorem Protocol.known_response : Known k (P.response q μ k F x) := fun ξ ξ' h => by
  simp only [Protocol.response]
  rw [P.known_cond ξ ξ' h, P.known_cond ξ ξ' h, P.known_cond ξ ξ' h]

theorem Protocol.cov_comm (F G : Ω → ℝ) : P.cov q μ k F G ξ = P.cov q μ k G F ξ := by
  simp only [Protocol.cov, mul_comm]

variable [IsProbabilityMeasure μ]

theorem Protocol.abs_centre_le (hq : Regular q μ) (k : ℕ) (x : V) (ξ : Record K) (ω : Ω) :
    |P.centre q μ k x ξ ω| ≤ 2 := by
  have h1 : |P.cond q μ k (fun _ => q x) ξ| ≤ 1 :=
    (P.abs_cond_le hq fun _ => hq.integrable _).trans
      (P.cond_le hq (fun _ => (hq.integrable _).abs) fun _ ω => hq.bound _ ω)
  exact (abs_sub _ _).trans (by linarith [hq.bound x ω])

omit [IsProbabilityMeasure μ] in
theorem Protocol.centre_measurable (hq : Regular q μ) (k : ℕ) (x : V) (ξ : Record K) :
    AEStronglyMeasurable (P.centre q μ k x ξ) μ :=
  (hq.measurable x).sub aestronglyMeasurable_const

theorem Protocol.integrable_centre (hq : Regular q μ) (k : ℕ) (x : V) (ξ : Record K)
    {G : Ω → ℝ} (hG : Integrable G μ) : Integrable (fun ω => G ω * P.centre q μ k x ξ ω) μ :=
  hG.mul_bdd (P.centre_measurable hq k x ξ) (ae_of_all _ fun ω => P.abs_centre_le hq k x ξ ω)

theorem Protocol.integrable_pair (hq : Regular q μ) (k l : ℕ) (x y : V) (ξ : Record K) :
    Integrable (fun ω => P.centre q μ k x ξ ω * P.centre q μ l y ξ ω) μ :=
  P.integrable_centre hq l y ξ (by
    simpa only [one_mul] using P.integrable_centre hq k x ξ (integrable_const (1:ℝ)))

omit [IsProbabilityMeasure μ] in
/-- A response is the mean against the centred signal. -/
theorem Protocol.response_eq (hq : Regular q μ) (hF : ∀ ξ, Integrable (F ξ) μ) :
    P.response q μ k F x ξ = P.cond q μ k (fun ξ ω => F ξ ω * P.centre q μ k x ξ ω) ξ := by
  have h : (fun ξ ω => F ξ ω * P.centre q μ k x ξ ω) = fun ξ ω =>
      F ξ ω * q x ω - P.cond q μ k (fun _ => q x) ξ * F ξ ω := by
    funext ξ ω
    simp only [Protocol.centre]
    ring
  rw [h, P.cond_sub hq (fun ξ => hq.integrable_mul x (hF ξ)) (fun ξ => (hF ξ).const_mul _),
    P.cond_mul P.known_cond, Protocol.response, mul_comm (P.cond q μ k F ξ)]

/-- The later of two centred signals leaves the covariance at its time. -/
theorem Protocol.cond_pair (hq : Regular q μ) (hkl : k ≤ l) :
    P.cond q μ l (fun ξ ω => P.centre q μ k x ξ ω * P.centre q μ l y ξ ω) ξ =
      P.cov q μ l (q x) (q y) ξ := by
  have hi (ξ : Record K) : Integrable (P.centre q μ k x ξ) μ :=
    (hq.integrable x).sub (integrable_const _)
  have h1 := P.response_eq (k := l) (x := y) (ξ := ξ) (F := P.centre q μ k x) hq hi
  rw [← h1, Protocol.response]
  have h2 : P.cond q μ l (P.centre q μ k x) ξ = P.cond q μ l (fun _ => q x) ξ -
      P.cond q μ k (fun _ => q x) ξ := by
    have h := P.cond_sub (k := l) (ξ := ξ) (Φ := fun _ => q x)
      (Ψ := fun ξ _ => P.cond q μ k (fun _ => q x) ξ) hq (fun _ => hq.integrable x)
      fun _ => integrable_const _
    rw [P.cond_record hq (P.known_cond.mono hkl)] at h
    exact h
  have h3 : P.cond q μ l (fun ξ ω => P.centre q μ k x ξ ω * q y ω) ξ =
      P.cond q μ l (fun _ ω => q x ω * q y ω) ξ -
        P.cond q μ k (fun _ => q x) ξ * P.cond q μ l (fun _ => q y) ξ := by
    have h4 : (fun ξ ω => P.centre q μ k x ξ ω * q y ω) = fun ξ ω =>
        q x ω * q y ω - P.cond q μ k (fun _ => q x) ξ * q y ω := by
      funext ξ ω
      simp only [Protocol.centre]
      ring
    rw [h4, P.cond_sub hq (fun _ => hq.integrable_mul y (hq.integrable x))
      (fun _ => (hq.integrable y).const_mul _), P.cond_mul (P.known_cond.mono hkl)]
  rw [h2, h3, Protocol.cov]
  ring

/-- Two centred signals with coefficients known at their times. -/
theorem Protocol.pair_le (hq : Regular q μ) {j : ℕ} (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ K)
    (hc : ∀ k ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ)
    (hp : ∀ (i : Fin K) ξ, 0 ≤ P.cov q μ i.val (q x) (q (P.site i)) ξ *
      P.cov q μ i.val (q y) (q (P.site i)) ξ) {s t : Record K → ℝ} (hs : Known k s)
    (ht : Known l t) (hs' : ∀ ξ, |s ξ| ≤ 1) (ht' : ∀ ξ, |t ξ| ≤ 1) (ξ : Record K) :
    P.cond q μ j (fun ξ ω => s ξ * P.centre q μ k x ξ ω * (t ξ * P.centre q μ l y ξ ω)) ξ ≤
      P.cov q μ j (q x) (q y) ξ := by
  have h1 : (fun ξ ω => s ξ * P.centre q μ k x ξ ω * (t ξ * P.centre q μ l y ξ ω)) =
      fun ξ ω => s ξ * t ξ * (P.centre q μ k x ξ ω * P.centre q μ l y ξ ω) := by
    funext ξ ω
    ring
  rw [h1, ← P.cond_tower hq (hjk.trans hkl) ((hs.mono hkl).comp₂ ht (· * ·))]
  refine le_trans (P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
    fun ξ _ => ?_) (P.cov_antitone hq (hq.integrable x) (hq.integrable y)
      (hq.integrable_mul y (hq.integrable x)) (hjk.trans hkl) hl hp ξ)
  rw [P.cond_pair hq hkl]
  refine mul_le_of_le_one_left (hc l ξ) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs' ξ)).trans (ht' ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
