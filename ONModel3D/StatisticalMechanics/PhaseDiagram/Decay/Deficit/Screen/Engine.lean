module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Union
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Quiet.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Result

/-! The screening at the end of a short segment in a model independent form: coordinates in
several layers with exponential moments, and a segment on which they change little in the mean
square. See non-gaussianity/positive/coarse.md (1) and positive/prune.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

/-- The assumptions on the coordinates: the scales of the layers and exponential moments. -/
structure Scaled {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω] (q : V → Ω → ℝ)
    (μ : Measure Ω) {B : ℕ} (layer : I → Fin B) (vec : I → V → ℝ) (α β : Fin B → ℝ) (α₀ : ℝ) :
    Prop where
  pos : ∀ l, 0 < α l ∧ 0 < β l
  le : ∀ l, α l ≤ α₀
  total : ∀ l, ∫ ω, Real.exp (|absolute q (fun i : {i // layer i = l} => vec i) ω| / β l) ∂μ ≤ 4
  single : ∀ i, ∫ ω, Real.exp (|coordinate q vec i ω| / α (layer i)) ∂μ ≤ 4

theorem Scaled.uniform {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω] {q : V → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hq : Signal q) {B : ℕ} {layer : I → Fin B}
    {vec : I → V → ℝ} {α β : Fin B → ℝ} {α₀ : ℝ} (h : Scaled q μ layer vec α β α₀) (i : I) :
    ∫ ω, Real.exp (|coordinate q vec i ω| / α₀) ∂μ ≤ 4 := by
  refine le_trans (integral_mono (tame_exp_abs (tame_coordinate hq vec i) _).integrable
    (tame_exp_abs (tame_coordinate hq vec i) _).integrable fun ω => ?_) (h.single i)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) (h.pos _).1 (h.le _))

theorem engine : ∃ C ≥ (1:ℝ), ∀ {V Ω I : Type} {p : MeasurableSpace Ω} [MeasurableSpace Ω]
    [Fintype V] [Fintype I] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (κ : Ω → Measure Ω), Signal q →
      (∀ x y, Correlated q μ (q x) (q y)) → Past p μ κ → ∀ (a b : ℕ), a ≤ b → b ≤ K →
        (∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) →
    ∀ (B : ℕ) (layer : I → Fin B) (vec : I → V → ℝ) (α β : Fin B → ℝ) (α₀ u ϑ t L δ w g ε : ℝ)
      (n n₀ : ℕ), 0 < α₀ → Scaled q μ layer vec α β α₀ → 1 ≤ u → (Fintype.card I : ℝ) ≤ Real.exp u →
        0 < ϑ → 0 < t → 1 ≤ n → Fintype.card I * t ^ 2 ≤ 1 → 1 ≤ L →
          Fintype.card I * (12 * α₀ ^ 2 * n ^ 2) ≤ L → 0 < δ → 300 * δ * L ^ 2 ≤ 1 → 1 ≤ w → 0 ≤ g →
            (∀ l, C * α l * β l * u ^ (5/2:ℝ) * Real.sqrt (2 * n₀) ≤ g) → (B:ℝ) ^ 2 * g ≤ w ^ 2 →
              (∀ i l, a ≤ l → l ≤ b → ∀ ξ, P.cond q μ l (fun ξ _ =>
                (P.cond q μ b (fun _ => coordinate q vec i) ξ -
                  P.cond q μ l (fun _ => coordinate q vec i) ξ) ^ 2) ξ ≤
                    ϑ * P.cond q μ l (fun _ ω => coordinate q vec i ω ^ 2) ξ) →
      C * (Fintype.card I + B) * Real.exp (-u) ≤ ε →
        Fintype.card I * (8 * Real.exp (-n) +
          C * Real.exp (-(t / (C * Real.sqrt (ϑ * (12 * α₀ ^ 2 * n ^ 2)))))) ≤ ε →
      ∃ ζ : Record K → Ω → ℝ, (∀ ξ, Measurable[p] (ζ ξ)) ∧ (∀ ξ ω, ζ ξ ω = 0 ∨ ζ ξ ω = 1) ∧
        Known b ζ ∧ (P.total q μ fun ξ ω => 1 - ζ ξ ω) ≤ (2 + δ⁻¹) * ε ∧
          ∀ ξ l, a ≤ l → l ≤ b → ∀ r, 1 ≤ r → r ≤ n₀ → P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ =>
            ζ ξ₁ ω₁ * ζ ξ₂ ω₂ * (∑ i, (expected κ (coordinate q vec) i ω₁ -
              P.cond q μ l (fun _ => coordinate q vec i) ξ) * (expected κ (coordinate q vec) i ω₂ -
                P.cond q μ l (fun _ => coordinate q vec i) ξ)) ^ (2*r)) ξ ≤
                  (90 * w ^ 2) ^ (2*r) := by
  classical
  obtain ⟨C₁, hC₁, H₁⟩ := layer_screen
  obtain ⟨C₂, hC₂, H₂⟩ := quiet_lost
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro V Ω I p mΩ _ _ K P q μ _ κ hq hc hP a b hab hb hs B layer vec α β α₀ u ϑ t L δ w g ε n n₀
    hα₀ hsc hu hI hϑ ht hn hIt hL hIL hδ hδ' hw hg hgw hBw hclock hε₁ hε₂
  have hq' := hq.regular μ
  set C := max C₁ C₂ with hC
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (hC₁.trans (le_max_left _ _))
  let U := coordinate q vec
  have hU := tame_coordinate hq vec
  have hX := hsc.uniform hq
  have hcard (l : Fin B) : (Fintype.card {i // layer i = l} : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_subtype_le _
  have hlay (l : Fin B) := H₁ P q μ hq hc b (fun i : {i // layer i = l} => vec i) (α l) (β l) u
    (hsc.pos l).1 (hsc.pos l).2 hu ((hcard l).trans hI) (hsc.total l) (fun i => by
      have h := hsc.single i
      rw [i.2] at h
      exact h) (2 * n₀)
  choose e e1 e2 e3 e4 e5 using hlay
  have te (l : Fin B) (ξ : Record K) : Tame (e l ξ) := ⟨e1 l ξ, 1, fun ω => by
    rw [abs_of_nonneg (e2 l ξ ω).1]
    exact (e2 l ξ ω).2⟩
  let f (ξ : Record K) (ω : Ω) : ℝ := ∏ l, e l ξ ω
  have tf (ξ : Record K) : Tame (f ξ) := tame_prod univ fun l _ => te l ξ
  have mf (ξ : Record K) (ω : Ω) := prod_mem (fun l => e2 l ξ ω) univ
  have kf : Known b f := fun ξ ξ' h => by
    funext ω
    exact Finset.prod_congr rfl fun l _ => by rw [e3 l ξ ξ' h]
  have hδ₂ : δ ≤ 1/2 := by nlinarith [one_le_pow₀ (n := 2) hL]
  -- the mass lost in the layers
  have lf : (P.total q μ fun ξ ω => 1 - f ξ ω) ≤ ε := by
    let ξ₀ : Record K := fun _ => true
    refine le_trans ?_ hε₁
    rw [P.total_eq hq' _ ξ₀]
    refine (P.cond_mono hq' (fun ξ => (tame_sub (tame_const 1) (tf ξ)).integrable)
      (fun ξ => (tame_sum univ fun l _ => tame_sub (tame_const 1) (te l ξ)).integrable)
        fun ξ ω => (mf ξ ω).2).trans ?_
    rw [P.cond_sum (Φ := fun l ξ ω => 1 - e l ξ ω) hq' _ fun l _ ξ =>
      (tame_sub (tame_const 1) (te l ξ)).integrable]
    have h1 (l : Fin B) : P.cond q μ 0 (fun ξ ω => 1 - e l ξ ω) ξ₀ ≤
        C * (Fintype.card {i // layer i = l} + 1) * Real.exp (-u) := by
      rw [← P.total_eq hq']
      refine (e4 l).trans ?_
      have : C₁ ≤ C := le_max_left _ _
      gcongr
    refine (Finset.sum_le_sum fun l _ => h1 l).trans_eq ?_
    have h2 := sum_layer layer fun _ => (1:ℝ)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
    rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  have lq := H₂ P q μ hq' a b hab hb U hU α₀ ϑ t L n hα₀ hϑ ht hn hIt hIL hX hclock
  have lq' : (P.mean q μ fun ξ => if Quiet P q μ U a b L ξ then 0 else 1) ≤ ε := by
    refine lq.trans (le_trans ?_ hε₂)
    have h1 : C₂ ≤ C := le_max_right _ _
    have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂
    gcongr
  have lp : ∫ ω, (if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then (0:ℝ) else 1) ∂μ ≤ ε := by
    refine (past_lost hP hU hα₀ hn hIL hX).trans (le_trans ?_ hε₂)
    have h1 : 0 ≤ C * Real.exp (-(t / (C * Real.sqrt (ϑ * (12 * α₀ ^ 2 * n ^ 2))))) := by positivity
    have h2 := Real.exp_pos (-(n:ℝ))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have ht' := test_test (P := P) (q := q) (μ := μ) (L := L) hP hab tf (fun ξ ω => (mf ξ ω).1.1) kf hU
    hδ₂
  refine ⟨test P q μ κ U a b L δ f, ht'.measurable, ht'.indicator, ht'.test_known,
    test_lost hq hP hab hb hs tf (fun ξ ω => (mf ξ ω).1.1) (fun ξ ω => (mf ξ ω).1.2) kf hU hδ hδ₂ lf
      lq' lp, fun ξ l hal hlb r hr hr' => ?_⟩
  refine test_overlap hq hP hal hlb hb hs tf (fun ξ ω => (mf ξ ω).1.1) (fun ξ ω => (mf ξ ω).1.2) kf hU
    hw hL hδ hδ' (n₀ := n₀) (fun η r hr hr' => ?_) ξ hr hr'
  have h1 := union_overlap (P := P) (b := b) (ξ := η) hq' layer te e2 hU
    (fun i => P.cond q μ b (fun _ => U i) η) hr (G := g ^ (2*r)) fun l => by
      have h2 := e5 l η r hr hr'
      simp only [(even_two_mul r).pow_abs] at h2
      refine h2.trans (pow_le_pow_left₀ ?_ (le_trans ?_ (hgw l)) _)
      · have := (hsc.pos l).1
        have := (hsc.pos l).2
        positivity
      · have h3 := (hsc.pos l).1.le
        have h4 := (hsc.pos l).2.le
        have h5 : C₁ ≤ C := le_max_left _ _
        have h6 : (r:ℝ) ≤ 2 * n₀ := by exact_mod_cast hr'
        gcongr
  refine h1.trans ?_
  rw [pow_mul w 2]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hBw (2*r))
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have h7 : (1:ℝ) ≤ B := by exact_mod_cast hB
    have h8 : ((B:ℝ) ^ 2) ^ (2*r) = (B:ℝ) ^ (2*r) * (B:ℝ) ^ (2*r) := by ring
    rw [h8]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ h7 (by omega)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
