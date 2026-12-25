module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Bound

/-! The closing inequality of non-gaussianity/positive/active.md for one stopped protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Stable

open MeasureTheory Finset

variable {V Ω : Type} [Fintype V] {K m : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Fin 2 → Ω → ℝ} {G : Record K → Ω → ℝ}
  {α : Fin K → Record K → ℝ} {step : V × Fin m ≃ Fin K} {Y τ c δ M ε A β r l : ℝ}

/-- The error of one step, linear in the lost event and quadratic in the change of the kept
response. -/
def error (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (T : Ω → ℝ) (G : Record K → Ω → ℝ)
    (α : Fin K → Record K → ℝ) (M l : ℝ) (k : Fin K) (ξ : Record K) : ℝ :=
  waste P q μ T G M k (P.site k) ξ + 2 * waste P q μ T G M 0 (P.site k) ξ +
    (l/2 * (α k ξ * (P.keptCov q μ G k T (q (P.site k)) ξ -
      P.keptCov q μ G 0 T (q (P.site k)) ξ) ^ 2) + 1/(2*l))

omit [Fintype V] in
theorem mean_constant (hq : Signal q) (t : ℝ) :
    P.mean q μ (fun _ => t) = t := by
  have h := (posterior_holds P q μ hq _ (tame_const t)).1
  simpa [Protocol.mean] using h

variable (hs : Stable P q μ T G α m step Y τ c δ M ε)
include hs

omit [IsProbabilityMeasure μ] in
theorem sum_step (f : Fin K → V → ℝ) :
    ∑ k, f k (P.site k) = ∑ t : Fin m, ∑ x, f (step (x,t)) x := by
  rw [← step.sum_comp,Fintype.sum_prod_type_right]
  simp only [hs.site]

theorem error_sum (hq : Signal q)
    (hqq : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hT : ∀ a, Tame (T a)) (hM : 0 ≤ M)
    (hA : ∀ a, Real.sqrt (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) +
      M * Real.sqrt (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤ A)
    (hr : Real.sqrt (∑ x, ∑ y, link μ (q x) (q y)) ≤ r) (hA₀ : 0 ≤ A) (hl : 0 < l) (a : Fin 2) :
    ∑ k, P.mean q μ (error P q μ (T a) G α M l k) ≤
      m * (3 * (A*r) + (l*ε + Fintype.card V / l)/2) := by
  have h1 (k : Fin K) : P.mean q μ (error P q μ (T a) G α M l k) =
      P.mean q μ (waste P q μ (T a) G M k (P.site k)) +
        2 * P.mean q μ (waste P q μ (T a) G M 0 (P.site k)) +
          (l/2 * P.mean q μ (fun ξ => α k ξ * (P.keptCov q μ G k (T a) (q (P.site k)) ξ -
            P.keptCov q μ G 0 (T a) (q (P.site k)) ξ) ^ 2) + 1/(2*l)) := by
    unfold error
    rw [P.mean_add_mean,P.mean_add_mean,P.mean_add_mean,P.mean_const_mul,P.mean_const_mul,
      mean_constant hq]
  simp only [h1]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum]
  have h2 := hs.sum_step fun k x => P.mean q μ (waste P q μ (T a) G M k x)
  have h3 := hs.sum_step fun _ x => P.mean q μ (waste P q μ (T a) G M 0 x)
  rw [h2,h3]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr hs.positive
  have b1 : ∑ t : Fin m, ∑ x, P.mean q μ (waste P q μ (T a) G M (step (x,t)) x) ≤ m * (A*r) := by
    refine (Finset.sum_le_card_nsmul _ _ (A*r) fun t _ => ?_).trans (by simp)
    exact hs.waste_sum hq hqq hT hM hA hr hA₀ a (fun x => (step (x,t)).val)
      fun x => (step (x,t)).isLt.le
  have b2 : ∑ t : Fin m, ∑ x, P.mean q μ (waste P q μ (T a) G M 0 x) ≤ m * (A*r) := by
    refine (Finset.sum_le_card_nsmul _ _ (A*r) fun t _ => ?_).trans (by simp)
    exact hs.waste_sum hq hqq hT hM hA hr hA₀ a (fun _ => 0) fun _ => Nat.zero_le _
  have b3 := (div_le_iff₀ hm).mp (hs.stable a)
  have b4 : ∑ _k : Fin K, 1/(2*l) = m * (Fintype.card V / l)/2 := by
    have hK := Fintype.card_congr step
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hK
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hK]
    push_cast
    field_simp
  rw [b4]
  have b5 := mul_le_mul_of_nonneg_left b3 (half_pos hl).le
  linarith

/-- The two blocks have a covariance at least of the order of the strength. -/
theorem link_ge (hq : Signal q)
    (hqq : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hT : ∀ a, Tame (T a))
    (hTq : ∀ a k x ξ, 0 ≤ P.cov q μ k (T a) (q x) ξ) (hTT : ∀ ξ, 0 ≤ P.cov q μ K (T 0) (T 1) ξ)
    (hM : 0 ≤ M) (hδ : δ ≤ 1/2) (hY : 0 < Y) (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    (hlow : ∀ a x, β ≤ link μ (T a) (q x))
    (hA : ∀ a, Real.sqrt (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) +
      M * Real.sqrt (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤ A)
    (hr : Real.sqrt (∑ x, ∑ y, link μ (q x) (q y)) ≤ r) (hA₀ : 0 ≤ A) (hl : 0 < l) :
    β^2/16 * (c*τ*Fintype.card V/Y) -
        β/2 * (τ/Y) * (3 * (A*r) + (l*ε + Fintype.card V / l)/2) ≤ link μ (T 0) (T 1) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr hs.positive
  have hw (a : Fin 2) (k : ℕ) (x : V) (ξ : Record K) := waste_nonneg (P := P) (q := q) (μ := μ)
    (G := G) hM (T a) k x ξ
  have he (a : Fin 2) (k : Fin K) (ξ : Record K) : 0 ≤ error P q μ (T a) G α M l k ξ := by
    have h1 := hw a k (P.site k) ξ
    have h2 := hw a 0 (P.site k) ξ
    have h3 := mul_nonneg (half_pos hl).le (mul_nonneg (hs.alive_mem k ξ).1 (sq_nonneg
      (P.keptCov q μ G k (T a) (q (P.site k)) ξ - P.keptCov q μ G 0 (T a) (q (P.site k)) ξ)))
    have h4 : 0 ≤ 1/(2*l) := by positivity
    unfold error
    linarith
  have hp (k : Fin K) (ξ : Record K) : β^2/16 * (α k ξ * P.gain k ξ^2) -
      β/4 * (τ/(Y*m)) * (error P q μ (T 0) G α M l k ξ + error P q μ (T 1) G α M l k ξ) ≤
        P.gain k ξ^2 * (P.cov q μ k (T 0) (q (P.site k)) ξ *
          P.cov q μ k (T 1) (q (P.site k)) ξ) := by
    have hg := hs.gain k ξ
    have hE := add_nonneg (he 0 k ξ) (he 1 k ξ)
    have hc := mul_nonneg (hTq 0 k (P.site k) ξ) (hTq 1 k (P.site k) ξ)
    rcases hs.alive k ξ with h | h
    · rw [h,zero_mul,mul_zero,zero_sub]
      have : 0 ≤ β/4 * (τ/(Y*m)) := by positivity
      exact (neg_nonpos.mpr (mul_nonneg this hE)).trans (mul_nonneg (sq_nonneg _) hc)
    · have ht : 1/2 ≤ P.cond q μ k G ξ / P.cond q μ 0 G ξ := by
        have h0 := hs.start_ge hq hδ ξ
        rw [le_div_iff₀ (by linarith)]
        have := hs.cond_le_one hq 0 ξ
        linarith [hs.half k ξ h]
      have h1 := product_ge hβ (hTq 0 k (P.site k) ξ) (hTq 1 k (P.site k) ξ)
        (hlow 0 (P.site k)) (hlow 1 (P.site k)) ht
      have h2 (a : Fin 2) : |P.cov q μ k (T a) (q (P.site k)) ξ -
          P.cond q μ k G ξ / P.cond q μ 0 G ξ * link μ (T a) (q (P.site k))| ≤
            error P q μ (T a) G α M l k ξ := by
        refine (hs.error_le hq hT hδ a k ξ h).trans ?_
        unfold error
        rw [h,one_mul]
        set D := P.keptCov q μ G k (T a) (q (P.site k)) ξ -
          P.keptCov q μ G 0 (T a) (q (P.site k)) ξ
        have h3 : |D| ≤ l/2 * D^2 + 1/(2*l) := by
          have h4 : 0 ≤ (l*|D| - 1)^2 / (2*l) := by positivity
          have h5 : (l*|D| - 1)^2 / (2*l) = l/2 * D^2 + 1/(2*l) - |D| := by
            rw [← sq_abs D]
            field_simp
            ring
          linarith
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (P.gain k ξ))
      refine le_trans ?_ h3
      rw [h,one_mul,mul_sub]
      have h4 := mul_le_mul_of_nonneg_right hg hE
      have h5 := mul_le_mul_of_nonneg_left (add_le_add (h2 0) (h2 1)) (sq_nonneg (P.gain k ξ))
      have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity : 0 ≤ β/4)
      linarith
  have hb := budget_holds P q μ hq (T 0) (T 1) (hT 0) (hT 1)
    (fun k ξ => mul_nonneg (hTq 0 k (P.site k) ξ) (hTq 1 k (P.site k) ξ)) hTT
  refine le_trans ?_ hb
  refine le_trans ?_ (P.mean_le_mean (hq.regular μ) fun ξ => Finset.sum_le_sum fun k _ => hp k ξ)
  rw [P.mean_finset_sum]
  have h1 (k : Fin K) : P.mean q μ (fun ξ => β^2/16 * (α k ξ * P.gain k ξ^2) -
      β/4 * (τ/(Y*m)) * (error P q μ (T 0) G α M l k ξ + error P q μ (T 1) G α M l k ξ)) =
      β^2/16 * P.mean q μ (fun ξ => α k ξ * P.gain k ξ^2) + -(β/4 * (τ/(Y*m))) *
        (P.mean q μ (error P q μ (T 0) G α M l k) + P.mean q μ (error P q μ (T 1) G α M l k)) := by
    rw [← P.mean_add_mean,← P.mean_const_mul,← P.mean_const_mul,← P.mean_add_mean]
    exact congrArg _ (funext fun ξ => by ring)
  simp only [h1]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    ← P.mean_finset_sum]
  have h2 := mul_le_mul_of_nonneg_left hs.clock (by positivity : 0 ≤ β^2/16)
  have h3 := add_le_add (hs.error_sum hq hqq hT hM hA hr hA₀ hl 0)
    (hs.error_sum hq hqq hT hM hA hr hA₀ hl 1)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ β/4 * (τ/(Y*m)))
  have h5 : β/4 * (τ/(Y*m)) * (m * (3 * (A*r) + (l*ε + Fintype.card V / l)/2) +
      m * (3 * (A*r) + (l*ε + Fintype.card V / l)/2)) =
        β/2 * (τ/Y) * (3 * (A*r) + (l*ε + Fintype.card V / l)/2) := by
    field_simp
    ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Stable
end
