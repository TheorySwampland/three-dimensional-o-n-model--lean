module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Test

/-! Screening at the end of a segment: there is a test which reads the past only and bounds
the overlaps of the predictions at all times of the segment and at all records. See
non-gaussianity/positive/prune.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I]
  {K a b l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Ω → Measure Ω} {ξ : Record K} {e : Record K → Ω → ℝ} {U : I → Ω → ℝ} {L δ w ε : ℝ}

theorem square_add_le {x y : I → ℝ} {s t : ℝ} (hx : ∑ i, x i ^ 2 ≤ s) (hy : ∑ i, y i ^ 2 ≤ t) :
    ∑ i, (x i + y i) ^ 2 ≤ 2 * s + 2 * t := by
  have h : ∑ i, (x i + y i) ^ 2 ≤ ∑ i, (2 * x i ^ 2 + 2 * y i ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith

/-- The overlaps of the predictions by the past with the test, at every record. -/
theorem test_overlap (hq : Signal q) (hP : Past p μ κ) (hal : a ≤ l) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (he : ∀ ξ, Tame (e ξ))
    (h0 : ∀ ξ ω, 0 ≤ e ξ ω) (h1 : ∀ ξ ω, e ξ ω ≤ 1) (hk : Known b e) (hU : ∀ i, Tame (U i))
    (hw : 1 ≤ w) (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : 300 * δ * L ^ 2 ≤ 1) {n₀ : ℕ}
    (hW : ∀ η, ∀ r, 1 ≤ r → r ≤ 2 * n₀ → P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - P.cond q μ b (fun _ => U i) η) *
        (U i ω₂ - P.cond q μ b (fun _ => U i) η)) ^ (2*r)) η ≤ w ^ (2*(2*r)))
    (ξ : Record K) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ n₀) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => test P q μ κ U a b L δ e ξ₁ ω₁ *
      test P q μ κ U a b L δ e ξ₂ ω₂ * (∑ i, (expected κ U i ω₁ - P.cond q μ l (fun _ => U i) ξ) *
        (expected κ U i ω₂ - P.cond q μ l (fun _ => U i) ξ)) ^ (2*r)) ξ ≤
          (90 * w ^ 2) ^ (2*r) := by
  have hq' := hq.regular μ
  have hab := hal.trans hlb
  have hδ₂ : δ ≤ 1/2 := by nlinarith [one_le_pow₀ (n := 2) hL]
  have ht := test_test (P := P) (q := q) (μ := μ) (L := L) hP hab he h0 hk hU hδ₂
  by_cases hquiet : ∃ η ∈ block l ξ, Quiet P q μ U a b L η
  swap
  · -- no quiet record is left, the test vanishes
    push Not at hquiet
    refine (cond_le_block hq' (c := 0) (fun ξ₁ => ?_) fun ξ₁ h₁ ω₁ => ?_).trans (by positivity)
    · exact (tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq' (2*r) (ht.tame_test hP)
        (ht.tame_test hP) (fun i _ => tame_sub_const (hP.tame (hU i)) _)
        (fun i _ => tame_sub_const (hP.tame (hU i)) _) ξ₁).integrable
    · have h2 : test P q μ κ U a b L δ e ξ₁ ω₁ = 0 :=
        ite_eq_right fun h3 => hquiet ξ₁ h₁ h3.1
      simp only [h2, zero_mul]
      exact (P.cond_const hq' 0).le
  obtain ⟨η₀, hη₀, hη₁⟩ := hquiet
  have hu (η : Record K) (hη : η ∈ block l ξ) (i : I) : P.cond q μ l (fun _ => U i) ξ =
      P.cond q μ l (fun _ => U i) η := P.known_cond ξ η (mem_block.mp hη)
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  refine prune_bound (e := quieted P q μ U a b L e) hq hP hlb hb h ht (fun ξ ω => ?_) hU hw
    (zero_le_one.trans hL) hδ.le hδ' (fun ξ ω h2 => ?_) ?_ (fun η hη => ?_) r fun η n hn => ?_
  · unfold quieted
    split_ifs
    · exact h1 ξ ω
    · exact zero_le_one
  · have h3 : Quiet P q μ U a b L ξ ∧ 1 - share κ e ξ ω ≤ δ ∧
        ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L := by
      by_contra h4
      rw [test, ite_eq_right h4] at h2
      exact zero_ne_one h2
    refine ⟨?_, h3.2.2⟩
    simp only [share, quieted, ite_eq_left h3.1]
    exact h3.2.1
  · simp only [hu η₀ hη₀]
    have h3 := square_add_le (hη₁.1 l hal hlb) hη₁.2
    simp only [sub_add_cancel] at h3
    linarith
  · by_cases h3 : Quiet P q μ U a b L η
    · refine Or.inr ?_
      simp only [hu η hη]
      have h4 : ∑ i, (P.cond q μ a (fun _ => U i) η - P.cond q μ l (fun _ => U i) η) ^ 2 ≤ 1 := by
        refine le_trans (le_of_eq ?_) (h3.1 l hal hlb)
        exact Finset.sum_congr rfl fun i _ => by ring
      have h5 := square_add_le (h3.1 b hab le_rfl) h4
      simp only [sub_add_sub_cancel] at h5
      linarith
    · refine Or.inl fun ξ' h' ω => ?_
      exact ite_eq_right fun h4 => h3 ((known_quiet hab η ξ' (mem_block.mp h')).mpr h4)
  · by_cases h3 : Quiet P q μ U a b L η
    · have h4 := all_powers (P := P) (l := b) (ξ := η) (n₀ := 2 * n₀) hq' he h0 h1 hU hw (hW η) n
        (hn.trans (by omega))
      refine le_trans (le_of_eq ?_) h4
      have h5 : ∀ ξ' ∈ block b η, ∀ ω, quieted P q μ U a b L e ξ' ω = e ξ' ω := fun ξ' h' ω =>
        ite_eq_left ((known_quiet hab η ξ' (mem_block.mp h')).mp h3)
      refine P.cond_congr fun ξ₁ h₁ ω₁ => P.cond_congr fun ξ₂ h₂ ω₂ => ?_
      simp only [h5 ξ₁ h₁ ω₁, h5 ξ₂ h₂ ω₂]
    · have h5 : ∀ ξ' ∈ block b η, ∀ ω, quieted P q μ U a b L e ξ' ω = 0 := fun ξ' h' ω =>
        ite_eq_right fun h4 => h3 ((known_quiet hab η ξ' (mem_block.mp h')).mpr h4)
      refine le_trans (le_of_eq ?_) (by positivity : (0:ℝ) ≤ w ^ (2*n))
      refine (P.cond_congr (Ψ := fun _ _ => 0) fun ξ₁ h₁ ω₁ => ?_).trans (P.cond_const hq' 0)
      simp only [h5 ξ₁ h₁, zero_mul]
      exact P.cond_const hq' 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
