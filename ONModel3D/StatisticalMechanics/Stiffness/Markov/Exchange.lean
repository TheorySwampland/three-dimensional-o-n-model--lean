module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import Mathlib.MeasureTheory.Integral.Prod

/-! Two readings of separate sets of spins under a positive weight. If the weight
changes little when the spins of one set are exchanged between two copies, the
covariance is bounded by the mean of this change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory LeeYang LayerBridge.Capacity

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+}
  {H F G L : (V → Spin N) → ℝ} {B : Finset V} {a b : ℝ}

omit [Fintype V] in
theorem splice_splice (B : Finset V) (σ τ : V → Spin N) :
    splice B (splice B σ τ) (splice B τ σ) = σ := by
  funext x
  by_cases hx : x ∈ B <;> simp [splice,hx]

theorem abs_exp_sub_le (x y : ℝ) {c d : ℝ} (hc : |x - y| ≤ c) (hd : |x - y| ≤ d) :
    |Real.exp x - Real.exp y| ≤ c * Real.exp x + d * Real.exp y := by
  have key (s t : ℝ) (h : s ≤ t) : Real.exp t - Real.exp s ≤ (t - s) * Real.exp t := by
    have h₁ := Real.add_one_le_exp (s - t)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos t).le
    rw [← Real.exp_add,sub_add_cancel] at h₂
    linarith
  have hc₀ := (abs_nonneg _).trans hc
  have hd₀ := (abs_nonneg _).trans hd
  rcases le_total x y with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hd
    have h₁ := mul_le_mul_of_nonneg_right hd (Real.exp_pos y).le
    have h₂ := mul_nonneg hc₀ (Real.exp_pos x).le
    linarith [key x y h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
    have h₁ := mul_le_mul_of_nonneg_right hc (Real.exp_pos x).le
    have h₂ := mul_nonneg hd₀ (Real.exp_pos y).le
    linarith [key y x h]

omit [DecidableEq V] in
theorem integrable_prior {g : (V → Spin N) → ℝ} (hg : Continuous g) :
    Integrable g (prior V N) := hg.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [DecidableEq V] in
private theorem integral_double (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    (∫ p : (V → Spin N) × (V → Spin N), (F p.1 - F p.2) * (G p.1 - G p.2) *
      Real.exp (H p.1 + H p.2) ∂(prior V N).prod (prior V N)) =
      2 * partition H ^ 2 * covariance H F G := by
  let e (σ : V → Spin N) := Real.exp (H σ)
  have he : Continuous e := hH.rexp
  have hp (g k : (V → Spin N) → ℝ) (hg : Continuous g) (hk : Continuous k) :
      Integrable (fun p : (V → Spin N) × (V → Spin N) => g p.1 * k p.2)
        ((prior V N).prod (prior V N)) := (integrable_prior hg).mul_prod (integrable_prior hk)
  have h₁ (p : (V → Spin N) × (V → Spin N)) : (F p.1 - F p.2) * (G p.1 - G p.2) *
      Real.exp (H p.1 + H p.2) = (F p.1 * G p.1 * e p.1) * e p.2 - (F p.1 * e p.1) * (G p.2 * e p.2) -
        ((G p.1 * e p.1) * (F p.2 * e p.2) - e p.1 * (F p.2 * G p.2 * e p.2)) := by
    simp only [e,Real.exp_add]
    ring
  simp only [h₁]
  have i₁ := hp (fun σ => F σ * G σ * e σ) e ((hF.mul hG).mul he) he
  have i₂ := hp (fun σ => F σ * e σ) (fun σ => G σ * e σ) (hF.mul he) (hG.mul he)
  have i₃ := hp (fun σ => G σ * e σ) (fun σ => F σ * e σ) (hG.mul he) (hF.mul he)
  have i₄ := hp e (fun σ => F σ * G σ * e σ) he ((hF.mul hG).mul he)
  refine (integral_sub (i₁.sub i₂) (i₃.sub i₄)).trans ?_
  refine (congrArg₂ (· - ·) (integral_sub i₁ i₂) (integral_sub i₃ i₄)).trans ?_
  rw [integral_prod_mul (fun σ => F σ * G σ * e σ) e,
    integral_prod_mul (fun σ => F σ * e σ) (fun σ => G σ * e σ),
    integral_prod_mul (fun σ => G σ * e σ) (fun σ => F σ * e σ),
    integral_prod_mul e (fun σ => F σ * G σ * e σ)]
  have hz := (LeeYang.partition_pos hH).ne'
  simp only [covariance,mean]
  change _ = 2 * (∫ σ, e σ ∂prior V N) ^ 2 * (_ / (∫ σ, e σ ∂prior V N) -
    _ / (∫ σ, e σ ∂prior V N) * (_ / ∫ σ, e σ ∂prior V N))
  change (∫ σ, e σ ∂prior V N) ≠ 0 at hz
  field_simp
  ring

/-- The covariance is at most the mean change of the weight under an exchange. -/
theorem abs_covariance_le_exchange (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    (hL : Continuous L) (ha : ∀ σ, |F σ| ≤ a) (hb : ∀ σ, |G σ| ≤ b)
    (hFB : ∀ σ τ, F (splice B σ τ) = F σ) (hGB : ∀ σ τ, G (splice B σ τ) = G τ)
    (h : ∀ σ τ, |H σ + H τ - (H (splice B σ τ) + H (splice B τ σ))| ≤ L σ) :
    |covariance H F G| ≤ 2 * a * b * mean H L := by
  let P := (prior V N).prod (prior V N)
  let X (p : (V → Spin N) × (V → Spin N)) := Real.exp (H p.1 + H p.2)
  let D (p : (V → Spin N) × (V → Spin N)) := (F p.1 - F p.2) * (G p.1 - G p.2)
  let w (p : (V → Spin N) × (V → Spin N)) := (splice B p.1 p.2,splice B p.2 p.1)
  have hs : MeasurePreserving w P P := splice_preserving B
  have hw : ∀ p, w (w p) = p := fun p => Prod.ext (splice_splice B _ _) (splice_splice B _ _)
  have hwc : Continuous w := by
    have hc (f g : (V → Spin N) × (V → Spin N) → V → Spin N) (hf : Continuous f)
        (hg : Continuous g) : Continuous fun p => splice B (f p) (g p) := by
      refine continuous_pi fun x => ?_
      by_cases hx : x ∈ B
      · simp only [splice,ite_eq_left hx]
        exact (continuous_apply x).comp hg
      · simp only [splice,ite_eq_right hx]
        exact (continuous_apply x).comp hf
    exact (hc _ _ continuous_fst continuous_snd).prodMk (hc _ _ continuous_snd continuous_fst)
  have hm : MeasurableEmbedding w := hwc.measurableEmbedding (Function.LeftInverse.injective hw)
  have hX : Continuous X := ((hH.comp continuous_fst).add (hH.comp continuous_snd)).rexp
  have hD : Continuous D := ((hF.comp continuous_fst).sub (hF.comp continuous_snd)).mul
    ((hG.comp continuous_fst).sub (hG.comp continuous_snd))
  have hi {g : (V → Spin N) × (V → Spin N) → ℝ} (hg : Continuous g) : Integrable g P :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDw (p) : D (w p) = -D p := by
    simp only [D,w,hFB,hGB]
    ring
  have h₁ : (∫ p, D p * X p ∂P) = -∫ p, D p * X (w p) ∂P := by
    rw [← hs.integral_comp hm,← integral_neg]
    exact integral_congr_ae (.of_forall fun p => by simp only [hDw,neg_mul])
  have h₂ : 2 * (∫ p, D p * X p ∂P) = ∫ p, D p * (X p - X (w p)) ∂P := by
    simp only [mul_sub]
    have h₃ : (∫ p, (D p * X p - D p * X (w p)) ∂P) =
        (∫ p, D p * X p ∂P) - ∫ p, D p * X (w p) ∂P :=
      integral_sub (hi (hD.mul hX)) (hi (hD.mul (hX.comp hwc)))
    rw [h₃]
    linarith
  have hab : 0 ≤ a * b := by
    obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure (prior V N)
    exact mul_nonneg ((abs_nonneg _).trans (ha σ)) ((abs_nonneg _).trans (hb σ))
  have hbound (p) : |D p * (X p - X (w p))| ≤
      4 * (a * b) * (L p.1 * X p) + 4 * (a * b) * (L (w p).1 * X (w p)) := by
    have h₃ : |D p| ≤ 4 * (a * b) := by
      rw [abs_mul]
      have h₄ := (abs_sub (F p.1) (F p.2)).trans (add_le_add (ha _) (ha _))
      have h₅ := (abs_sub (G p.1) (G p.2)).trans (add_le_add (hb _) (hb _))
      refine (mul_le_mul h₄ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₄)).trans_eq ?_
      ring
    have h₆ : |X p - X (w p)| ≤ L p.1 * X p + L (w p).1 * X (w p) := by
      refine abs_exp_sub_le _ _ (h p.1 p.2) ?_
      have h₇ := h (w p).1 (w p).2
      rw [show splice B (w p).1 (w p).2 = p.1 from splice_splice B _ _,
        show splice B (w p).2 (w p).1 = p.2 from splice_splice B _ _,abs_sub_comm] at h₇
      exact h₇
    rw [abs_mul,← mul_add]
    exact mul_le_mul h₃ h₆ (abs_nonneg _) (by positivity)
  have hL₁ : Continuous fun p : (V → Spin N) × (V → Spin N) => L p.1 * X p :=
    (hL.comp continuous_fst).mul hX
  have hsum : (∫ p, L p.1 * X p ∂P) = partition H ^ 2 * mean H L := by
    have h₈ : ∀ p : (V → Spin N) × (V → Spin N),
        L p.1 * X p = (L p.1 * Real.exp (H p.1)) * Real.exp (H p.2) := fun p => by
      simp only [X,Real.exp_add]
      ring
    simp only [h₈]
    refine (integral_prod_mul (μ := prior V N) (ν := prior V N) (fun σ => L σ * Real.exp (H σ))
      fun σ => Real.exp (H σ)).trans ?_
    change _ * partition H = partition H ^ 2 * (_ / partition H)
    have hz := (LeeYang.partition_pos hH).ne'
    field_simp
  have h₉ : |2 * ∫ p, D p * X p ∂P| ≤ 8 * (a * b) * (partition H ^ 2 * mean H L) := by
    rw [h₂]
    refine (abs_integral_le_integral_abs.trans (integral_mono
      (hi (hD.mul (hX.sub (hX.comp hwc)))).abs
      (((hi hL₁).const_mul _).add ((hi (hL₁.comp hwc)).const_mul _)) hbound)).trans_eq ?_
    have h₁₀ : (∫ p, L (w p).1 * X (w p) ∂P) = ∫ p, L p.1 * X p ∂P :=
      hs.integral_comp hm fun p => L p.1 * X p
    refine (integral_add' ((hi hL₁).const_mul _) ((hi (hL₁.comp hwc)).const_mul _)).trans ?_
    rw [integral_const_mul,integral_const_mul]
    refine (congrArg₂ (fun x y => 4 * (a * b) * x + 4 * (a * b) * y) hsum (h₁₀.trans hsum)).trans ?_
    ring
  rw [show (∫ p, D p * X p ∂P) = _ from integral_double hH hF hG] at h₉
  have hz := pow_pos (LeeYang.partition_pos hH) 2
  rw [show 2 * (2 * partition H ^ 2 * covariance H F G) =
    partition H ^ 2 * (4 * covariance H F G) by ring,abs_mul,abs_of_pos hz,
    show 8 * (a * b) * (partition H ^ 2 * mean H L) =
      partition H ^ 2 * (8 * (a * b) * mean H L) by ring] at h₉
  have h₁₁ := le_of_mul_le_mul_left h₉ hz
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at h₁₁
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
