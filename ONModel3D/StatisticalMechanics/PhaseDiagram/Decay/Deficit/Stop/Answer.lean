module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Readout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Record

/-! The stability of the responses from the change of the frozen columns up to the common stop,
non-gaussianity/positive/active.md, the section on the time of activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset MeasureTheory Ladder

variable {Ω : Type} [MeasurableSpace Ω] {S : Finset Site} {K m : ℕ} {P : Protocol ↥S K}
  {q : ↥S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every site is read once in every phase. -/
theorem count_faces {step : ↥S × Fin m ≃ Fin K} (h : ∀ x t, P.site (step (x,t)) = x) (x : ↥S) :
    Endpoint.count P.site x K = m := by
  have h₁ : Endpoint.count P.site x K = #(univ.map ⟨fun t : Fin m => step (x,t),fun t t' k =>
      (Prod.mk.inj (step.injective k)).2⟩) := by
    rw [Endpoint.count]
    congr 1
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_map]
    obtain ⟨⟨y,t⟩,rfl⟩ := step.surjective k
    constructor
    · intro hk
      have h₂ : y = x := by
        rw [← h y t]
        tauto
      exact ⟨t,by rw [h₂]; rfl⟩
    · rintro ⟨t',ht⟩
      have h₂ := step.injective ht
      have h₃ : x = y := (Prod.mk.inj h₂).1
      have h₄ : P.site (step (y,t)) = x := by rw [h,h₃]
      have h₅ := (step (y,t)).isLt
      tauto
  rw [h₁,card_map,card_univ,Fintype.card_fin]

open scoped Classical in
/-- The indicator that a step is taken. -/
def aliveAt (act : ℕ → Record K → Prop) (k : Fin K) (ξ : Record K) : ℝ :=
  if Schatten.live act k ξ then 1 else 0

open scoped Classical in
/-- The stable responses from the change of the columns. -/
theorem stable_of_change (hq : Regular q μ) {step : ↥S × Fin m ≃ Fin K} {R : ℕ} {Y τ γ c₁ C₁ : ℝ}
    (hf : Faces P q μ step R Y τ γ c₁ C₁) (hY : 0 < Y) (hτ : 0 ≤ τ) {T : Fin 2 → Ω → ℝ}
    {G : Record K → Ω → ℝ} (hG : ∀ ξ ω, G ξ ω = 0 ∨ G ξ ω = 1) (hGm : ∀ ξ, Measurable (G ξ))
    {act : ℕ → Record K → Prop} (ha : ∀ j, Known j (act j))
    (hstop : P.mean q μ (fun ξ => if ∀ k < K, Schatten.live act k ξ then 0 else 1) ≤ c₁/2)
    (hhalf : ∀ k ξ, Schatten.live act k ξ → 1/2 ≤ P.cond q μ k G ξ) {δ M ε : ℝ}
    (hlost : (P.total q μ fun ξ ω => 1 - G ξ ω) ≤ δ) (hbound : ∀ a ξ ω, G ξ ω = 1 → |T a ω| ≤ M)
    {A : ℝ} {L N J : ℕ} (hL : 1 ≤ L) (H : ↥S → ℕ) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hJ : 1 ≤ J)
    (b : Fin 2 → ℕ → Record K → Walk.Entry ↥S → ℝ)
    (hb : ∀ a k ξ x, P.keptCov q μ G k (T a) (q x) ξ = √Y * b a k ξ ⟨1,fun _ => x⟩)
    (hchange : ∀ a, P.mean q μ (fun ξ => ‖vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
          (Schatten.halted act (b a)) K ξ - vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
            (Schatten.halted act (b a)) 0 ξ‖ ^ 2) ≤ ε / (8 * Y)) :
    Stable P q μ T G (aliveAt act) m step Y τ (c₁/2) δ M ε := by
  have hm : (0:ℝ) < m := by exact_mod_cast hf.positive
  have hK : (K:ℝ) = Fintype.card ↥S * m := by
    have h₁ := Fintype.card_congr step
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₁
    exact_mod_cast h₁.symm
  have mean_eq (X : Record K → ℝ) : P.mean q μ X = (P.tree hq).mean X := (P.tree_mean hq X).symm
  have hmean_sum (X : Fin K → Record K → ℝ) :
      P.mean q μ (fun ξ => ∑ k, X k ξ) = ∑ k, P.mean q μ (X k) := by
    simp only [mean_eq]
    exact (P.tree hq).mean_sum univ X
  refine
    { positive := hf.positive
      site := hf.site
      indicator := hG
      measurable := hGm
      alive := fun k ξ => ?_
      known := fun k ξ ξ' h => ?_
      gain := hf.gain
      clock := ?_
      lost := hlost
      bound := hbound
      half := fun k ξ h => ?_
      stable := fun a => ?_ }
  · unfold aliveAt
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · have h₁ : Schatten.live act k ξ ↔ Schatten.live act k ξ' :=
      ⟨fun h₂ j hj => (ha j ξ ξ' (h.mono hj)) ▸ h₂ j hj,
        fun h₂ j hj => (ha j ξ ξ' (h.mono hj)).symm ▸ h₂ j hj⟩
    simp only [aliveAt,h₁]
  · let p (ξ : Record K) : ℝ := if ∀ k < K, Schatten.live act k ξ then 0 else 1
    have h₁ (k : Fin K) : c₁ * τ / (Y * m) - τ / (Y*m) * (c₁/2) ≤
        P.mean q μ fun ξ => aliveAt act k ξ * P.gain k ξ ^ 2 := by
      have h₂ : P.mean q μ (fun ξ => P.gain k ξ ^ 2) - τ / (Y*m) * P.mean q μ p ≤
          P.mean q μ fun ξ => aliveAt act k ξ * P.gain k ξ ^ 2 := by
        simp only [mean_eq]
        rw [← (P.tree hq).mean_mul,← (P.tree hq).mean_sub]
        refine Schatten.Tree.mean_mono fun ξ => ?_
        have h₃ := hf.gain k ξ
        by_cases h : Schatten.live act k ξ
        · have h₄ : 0 ≤ τ / (Y*m) * p ξ := by
            simp only [p]
            split_ifs <;> positivity
          simp only [aliveAt,h,ite_true,one_mul]
          linarith
        · have h₄ : p ξ = 1 := ite_eq_right fun h₅ => h (h₅ k k.isLt)
          simp only [aliveAt,h,ite_false,zero_mul,h₄,mul_one]
          linarith
      have h₃ := hf.active k
      have h₄ := mul_le_mul_of_nonneg_left hstop (by positivity : 0 ≤ τ / (Y*m))
      change τ / (Y*m) * P.mean q μ p ≤ _ at h₄
      linarith
    rw [hmean_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => h₁ k)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hK]
    field_simp
    ring
  · unfold aliveAt at h
    split_ifs at h with h₁
    · exact hhalf k ξ h₁
    · norm_num at h
  · have h₁ (ξ : Record K) : (∑ k : Fin K, aliveAt act k ξ *
        (P.keptCov q μ G k (T a) (q (P.site k)) ξ - P.keptCov q μ G 0 (T a) (q (P.site k)) ξ) ^ 2) / m ≤
        8 * Y * ‖vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
          (Schatten.halted act (b a)) K ξ - vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
            (Schatten.halted act (b a)) 0 ξ‖ ^ 2 := by
      have h₂ := readout (J := J) (A := A) (N := N) hL H hv (fun x => (count_faces hf.site x).le)
        (Nat.one_le_iff_ne_zero.mpr hf.positive.ne') hJ (b a) act ξ
      have h₃ : (∑ k : Fin K, aliveAt act k ξ *
          (P.keptCov q μ G k (T a) (q (P.site k)) ξ - P.keptCov q μ G 0 (T a) (q (P.site k)) ξ) ^ 2) =
          Y * ∑ k : Fin K, if Schatten.live act k ξ then
            (b a k ξ ⟨1,fun _ => P.site k⟩ - b a 0 ξ ⟨1,fun _ => P.site k⟩) ^ 2 else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [hb,hb,← mul_sub,mul_pow,Real.sq_sqrt hY.le,aliveAt]
        split_ifs <;> ring
      rw [h₃,mul_div_assoc]
      have h₄ := mul_le_mul_of_nonneg_left h₂ hY.le
      refine h₄.trans ?_
      have h₅ : v^2 ≤ 1 := pow_le_one₀ hv.le hv1
      have h₆ := sq_nonneg ‖vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
        (Schatten.halted act (b a)) K ξ - vector (final (J := J)) (Endpoint.coef P.site m A L N H v) table
          (Schatten.halted act (b a)) 0 ξ‖
      have h₇ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hY.le h₆)
      linarith
    have h₂ : (∑ k : Fin K, P.mean q μ fun ξ => aliveAt act k ξ *
        (P.keptCov q μ G k (T a) (q (P.site k)) ξ -
          P.keptCov q μ G 0 (T a) (q (P.site k)) ξ) ^ 2) / m ≤ 8 * Y * (ε / (8*Y)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hchange a) (by positivity))
      rw [← hmean_sum,div_eq_inv_mul]
      simp only [mean_eq]
      rw [← (P.tree hq).mean_mul,← (P.tree hq).mean_mul]
      refine Schatten.Tree.mean_mono fun ξ => ?_
      have h₃ := h₁ ξ
      rwa [div_eq_inv_mul] at h₃
    refine h₂.trans (le_of_eq ?_)
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
