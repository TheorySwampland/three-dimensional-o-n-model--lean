module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Overlap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Power

/-! Screening at the end of a segment: the test which reads the past only, its probability and
the overlaps at all times of the segment. See non-gaussianity/positive/prune.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

open scoped Classical in
theorem measurable_two {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (s t : ℝ) : Measurable fun ω => if f ω ≤ s ∧ g ω ≤ t then (1:ℝ) else 0 :=
  Measurable.ite ((measurableSet_le hf measurable_const).inter
    (measurableSet_le hg measurable_const)) measurable_const measurable_const

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I]
  {K a b l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} {κ : Ω → Measure Ω}
  {ξ : Record K} {e : Record K → Ω → ℝ} {U : I → Ω → ℝ} {L δ w ε : ℝ}

/-- The posterior means of the coordinates move little during the segment and are not large. -/
def Quiet (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (U : I → Ω → ℝ) (a b : ℕ) (L : ℝ)
    (ξ : Record K) : Prop :=
  (∀ l, a ≤ l → l ≤ b → ∑ i, (P.cond q μ l (fun _ => U i) ξ - P.cond q μ a (fun _ => U i) ξ) ^ 2 ≤
    1) ∧ ∑ i, P.cond q μ a (fun _ => U i) ξ ^ 2 ≤ L

theorem known_quiet (hab : a ≤ b) : Known b (Quiet P q μ U a b L) := fun ξ ξ' h => by
  have h1 (l : ℕ) (hl : l ≤ b) (i : I) : P.cond q μ l (fun _ => U i) ξ =
      P.cond q μ l (fun _ => U i) ξ' := P.known_cond ξ ξ' (h.mono hl)
  simp only [Quiet, h1 a hab]
  refine propext (and_congr_left fun _ => forall_congr' fun l => forall₂_congr fun _ hl => ?_)
  simp only [h1 l hl]

open scoped Classical in
/-- The samples which are kept on the quiet records. -/
def quieted (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (U : I → Ω → ℝ) (a b : ℕ) (L : ℝ)
    (e : Record K → Ω → ℝ) (ξ : Record K) (ω : Ω) : ℝ := if Quiet P q μ U a b L ξ then e ξ ω else 0

open scoped Classical in
/-- The test in the past. -/
def test (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (κ : Ω → Measure Ω) (U : I → Ω → ℝ)
    (a b : ℕ) (L δ : ℝ) (e : Record K → Ω → ℝ) (ξ : Record K) (ω : Ω) : ℝ :=
  if Quiet P q μ U a b L ξ ∧ 1 - share κ e ξ ω ≤ δ ∧ ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then 1 else 0


/-- The kept samples and the test fit together. -/
theorem test_test (hP : Past p μ κ) (hab : a ≤ b) (he : ∀ ξ, Tame (e ξ)) (h0 : ∀ ξ ω, 0 ≤ e ξ ω)
    (hk : Known b e) (hU : ∀ i, Tame (U i)) (hδ : δ ≤ 1/2) :
    Test p κ b (quieted P q μ U a b L e) (test P q μ κ U a b L δ e) where
  tame ξ := by
    unfold quieted
    split_ifs
    · exact he ξ
    · exact tame_const 0
  nonneg ξ ω := by
    unfold quieted
    split_ifs
    · exact h0 ξ ω
    · exact le_rfl
  known ξ ξ' h := by
    funext ω
    unfold quieted
    rw [hk ξ ξ' h]
    by_cases h1 : Quiet P q μ U a b L ξ
    · rw [ite_eq_left h1, ite_eq_left ((known_quiet hab ξ ξ' h).mp h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((known_quiet hab ξ ξ' h).mpr h2)]
  measurable ξ := by
    unfold test
    by_cases h1 : Quiet P q μ U a b L ξ
    · simp only [h1, true_and]
      have m1 : Measurable[p] fun ω => 1 - share κ e ξ ω := (hP.measurable _ (he ξ)).const_sub 1
      have m2 := hP.measurable _ (tame_sum univ fun i _ => tame_pow (hU i) 2)
      exact @measurable_two Ω p _ _ m1 m2 δ L
    · simp only [h1, false_and, ite_false]
      exact @measurable_const _ _ _ p _
  indicator ξ ω := by
    unfold test
    split_ifs <;> simp
  test_known ξ ξ' h := by
    funext ω
    unfold test
    have h1 := known_quiet (P := P) (q := q) (μ := μ) (U := U) (L := L) hab ξ ξ' h
    have h2 : share κ e ξ ω = share κ e ξ' ω := by rw [share, share, hk ξ ξ' h]
    rw [h2]
    by_cases h3 : Quiet P q μ U a b L ξ ∧ 1 - share κ e ξ' ω ≤ δ ∧
        ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L
    · rw [ite_eq_left h3, ite_eq_left ⟨h1.mp h3.1, h3.2⟩]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ⟨h1.mpr h4.1, h4.2⟩]
  half ξ ω h := by
    have h1 : Quiet P q μ U a b L ξ ∧ 1 - share κ e ξ ω ≤ δ ∧
        ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L := by
      by_contra h2
      rw [test, ite_eq_right h2] at h
      exact zero_ne_one h
    have h2 : share κ (quieted P q μ U a b L e) ξ ω = share κ e ξ ω := by
      simp only [share, quieted, ite_eq_left h1.1]
    rw [h2]
    linarith [h1.2.1]

variable [IsProbabilityMeasure μ]

open scoped Classical in
/-- The probability that the test fails. -/
theorem test_lost (hq : Signal q) (hP : Past p μ κ) (hab : a ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (he : ∀ ξ, Tame (e ξ))
    (h0 : ∀ ξ ω, 0 ≤ e ξ ω) (h1 : ∀ ξ ω, e ξ ω ≤ 1) (hk : Known b e) (hU : ∀ i, Tame (U i))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hε : (P.total q μ fun ξ ω => 1 - e ξ ω) ≤ ε)
    (hε₁ : (P.mean q μ fun ξ => if Quiet P q μ U a b L ξ then 0 else 1) ≤ ε)
    (hε₂ : ∫ ω, (if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then 0 else 1) ∂μ ≤ ε) :
    (P.total q μ fun ξ ω => 1 - test P q μ κ U a b L δ e ξ ω) ≤ (2 + δ⁻¹) * ε := by
  have hq' := hq.regular μ
  have ht := test_test (P := P) (q := q) (L := L) hP hab he h0 hk hU hδ'
  let ξ₀ : Record K := fun _ => true
  have m2 : Measurable fun ω => ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω :=
    (hP.measurable _ (tame_sum univ fun i _ => tame_pow (hU i) 2)).mono hP.le le_rfl
  have t2 : Tame fun ω => if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then (0:ℝ) else 1 :=
    ⟨Measurable.ite (measurableSet_le m2 measurable_const) measurable_const measurable_const, 1,
      fun ω => by
        dsimp only
        split_ifs <;> simp⟩
  have hc (ξ : Record K) : Tame fun ω => 1 - share κ e ξ ω :=
    tame_sub (tame_const 1) (hP.tame (he ξ))
  have hs (ξ : Record K) (ω : Ω) : 1 - share κ e ξ ω = 1 * ∫ ω', (1 - e ξ ω') ∂κ ω := by
    have := hP.prob ω
    rw [integral_sub (integrable_const 1) (he ξ).integrable]
    simp [share]
  have h2 : (P.total q μ fun ξ ω => 1 - share κ e ξ ω) ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    have h3 := cond_past (P := P) (l := 0) (ξ := ξ₀) (G := fun _ _ => 1)
      (H := fun ξ ω => 1 - e ξ ω) hq hP (Nat.zero_le b) hb h
      (fun _ => @measurable_const _ _ _ p _) (fun _ => tame_const 1)
      (fun ξ => tame_sub (tame_const 1) (he ξ)) (fun _ => known_const _)
      (hk.comp fun f ω => 1 - f ω)
    rw [P.total_eq hq' _ ξ₀, P.total_eq hq' _ ξ₀]
    simp only [hs]
    rw [← h3]
    simp only [one_mul]
  rw [P.total_eq hq' _ ξ₀] at h2 ⊢
  rw [Protocol.mean, P.total_eq hq' _ ξ₀] at hε₁
  have h3 : P.cond q μ 0 (fun ξ ω => 1 - test P q μ κ U a b L δ e ξ ω) ξ₀ ≤
      P.cond q μ 0 (fun ξ ω => ((if Quiet P q μ U a b L ξ then 0 else 1) +
        δ⁻¹ * (1 - share κ e ξ ω)) +
          if ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L then (0:ℝ) else 1) ξ₀ := by
    refine P.cond_mono hq' (fun ξ => (tame_sub (tame_const 1) (ht.tame_test hP ξ)).integrable)
      (fun ξ => (tame_add (tame_add (tame_const _) ((tame_const _).mul (hc ξ))) t2).integrable)
      fun ξ ω => ?_
    have h4 : 0 ≤ 1 - share κ e ξ ω := by
      rw [hs, one_mul]
      exact integral_nonneg fun ω' => sub_nonneg.mpr (h1 ξ ω')
    have h5 : 0 ≤ δ⁻¹ * (1 - share κ e ξ ω) := mul_nonneg (inv_nonneg.mpr hδ.le) h4
    unfold test
    by_cases g1 : Quiet P q μ U a b L ξ
    · by_cases g2 : ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L
      · by_cases g3 : 1 - share κ e ξ ω ≤ δ
        · simp only [g1, g2, g3, and_self, ite_true]
          linarith
        · have h6 : 1 ≤ δ⁻¹ * (1 - share κ e ξ ω) := by
            rw [← div_eq_inv_mul, le_div_iff₀ hδ]
            linarith
          simp only [g1, g2, g3, and_true, and_false, ite_true, ite_false]
          linarith
      · simp only [g1, g2, and_false, ite_true, ite_false]
        linarith
    · simp only [g1, false_and, ite_false]
      split_ifs <;> linarith
  refine h3.trans ?_
  rw [P.cond_add hq' (fun ξ => (tame_add (tame_const _) ((tame_const _).mul (hc ξ))).integrable)
      fun _ => t2.integrable, P.cond_add hq' (fun _ => integrable_const _)
        fun ξ => ((tame_const _).mul (hc ξ)).integrable, P.cond_smul,
    P.cond_posterior hq' t2.integrable]
  have h7 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  simp only [Protocol.mass_zero, Protocol.like_zero, mul_one, div_one]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
