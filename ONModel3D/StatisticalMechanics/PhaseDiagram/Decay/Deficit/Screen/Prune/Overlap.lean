module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Error

/-! The overlap of the predictions by the past of a screened sample, at every time before the
end of a segment. See non-gaussianity/positive/prune.md (3) and (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I] {K l b : ℕ}
  {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Ω → Measure Ω} {ξ : Record K} {e ζ : Record K → Ω → ℝ} {U : I → Ω → ℝ} {c : I → ℝ}

omit [Fintype I] in
theorem pair_mono (hq : Regular q μ) {Φ Ψ : Record K → Ω → Record K → Ω → ℝ}
    (hΦ : ∀ ξ₁, Integrable (fun ω₁ => P.cond q μ l (Φ ξ₁ ω₁) ξ) μ)
    (hΨ : ∀ ξ₁, Integrable (fun ω₁ => P.cond q μ l (Ψ ξ₁ ω₁) ξ) μ)
    (h : ∀ ξ₁ ω₁, P.cond q μ l (Φ ξ₁ ω₁) ξ ≤ P.cond q μ l (Ψ ξ₁ ω₁) ξ) :
    P.pair q μ l Φ ξ ≤ P.pair q μ l Ψ ξ := P.cond_mono hq hΦ hΨ h

/-- One of two predictions may be replaced by the sample. -/
theorem half_project (hq : Signal q) (hP : Past p μ κ) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (ht : Test p κ b e ζ)
    (hU : ∀ i, Tame (U i)) {a : Record K → Ω → ℝ} {x : I → Record K → Ω → ℝ}
    (ha : ∀ ξ, Tame (a ξ)) (h0 : ∀ ξ ω, 0 ≤ a ξ ω) (hx : ∀ i ξ, Tame (x i ξ)) (r : ℕ) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => a ξ₁ ω₁ * ζ ξ₂ ω₂ *
      (∑ i, x i ξ₁ ω₁ * (centred κ e U i ξ₂ ω₂ - c i)) ^ (2*(r+1))) ξ ≤
        2 * P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => a ξ₁ ω₁ * e ξ₂ ω₂ *
          (∑ i, x i ξ₁ ω₁ * (U i ω₂ - c i)) ^ (2*(r+1))) ξ := by
  have hq' := hq.regular μ
  have t1 := tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq' (2*(r+1)) ha
    (ht.tame_test hP) hx fun i ξ => tame_sub_const (tame_centred hP ht.tame ht.nonneg hU i ξ) (c i)
  have t2 := tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq' (2*(r+1)) ha ht.tame hx
    fun i _ => tame_sub_const (hU i) (c i)
  rw [Protocol.pair, Protocol.pair, ← P.cond_smul]
  refine P.cond_mono hq' (fun ξ => (t1 ξ).integrable) (fun ξ => (t2 ξ).integrable.const_mul _)
    fun ξ₁ ω₁ => ?_
  have h1 := project_le (P := P) (ξ := ξ) (c := c) hq hP hlb hb h ht hU (fun i => x i ξ₁ ω₁) r
  simp only [mul_assoc (a ξ₁ ω₁), P.cond_smul]
  have h2 := mul_le_mul_of_nonneg_left h1 (h0 ξ₁ ω₁)
  linarith

/-- The overlap of the screened means given the past. -/
theorem pair_project (hq : Signal q) (hP : Past p μ κ) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (ht : Test p κ b e ζ)
    (hU : ∀ i, Tame (U i)) (r : ℕ) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
      (∑ i, (centred κ e U i ξ₁ ω₁ - c i) * (centred κ e U i ξ₂ ω₂ - c i)) ^ (2*(r+1))) ξ ≤
        4 * P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
          (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*(r+1))) ξ := by
  have hq' := hq.regular μ
  have hs (i : I) (ξ : Record K) := tame_sub_const (tame_centred hP ht.tame ht.nonneg hU i ξ) (c i)
  have hX (i : I) (_ : Record K) := tame_sub_const (hU i) (c i)
  have h0 (ξ : Record K) (ω : Ω) : 0 ≤ ζ ξ ω := by
    rcases ht.indicator ξ ω with h | h <;> simp [h]
  have h1 := half_project (P := P) (ξ := ξ) (c := c) hq hP hlb hb h ht hU (ht.tame_test hP) h0 hs r
  have h2 := half_project (P := P) (ξ := ξ) (c := c) hq hP hlb hb h ht hU ht.tame ht.nonneg hX r
  have h3 := pair_swap (P := P) (l := l) (ξ := ξ) hq' (2*(r+1)) (ht.tame_test hP) ht.tame hs hX
  rw [h3] at h1
  linarith

/-- The mean of a sample given the past. -/
def expected (κ : Ω → Measure Ω) (U : I → Ω → ℝ) (i : I) (ω : Ω) : ℝ := ∫ ω', U i ω' ∂κ ω

/-- The overlap of the predictions by the past, positive/prune.md (6). -/
theorem prune_bound (hq : Signal q) (hP : Past p μ κ) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (ht : Test p κ b e ζ)
    (he : ∀ ξ ω, e ξ ω ≤ 1) (hU : ∀ i, Tame (U i)) {w δ L : ℝ} (hw : 1 ≤ w) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hδ' : 300 * δ * L ^ 2 ≤ 1) (hζ : ∀ ξ ω, ζ ξ ω = 1 →
      1 - share κ e ξ ω ≤ δ ∧ ∫ ω', ∑ i, U i ω' ^ 2 ∂κ ω ≤ L) (hc : ∑ i, c i ^ 2 ≤ 4 * L)
    (hg : ∀ η ∈ block l ξ, (∀ ξ' ∈ block b η, ∀ ω, e ξ' ω = 0) ∨
      ∑ i, (P.cond q μ b (fun _ => U i) η - c i) ^ 2 ≤ 2 ^ 2) (r : ℕ)
    (hW : ∀ η, ∀ n ≤ 2 * (r+1), P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - P.cond q μ b (fun _ => U i) η) *
        (U i ω₂ - P.cond q μ b (fun _ => U i) η)) ^ n) η ≤ w ^ (2 * n)) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
      (∑ i, (expected κ U i ω₁ - c i) * (expected κ U i ω₂ - c i)) ^ (2*(r+1))) ξ ≤
        (90 * w ^ 2) ^ (2*(r+1)) := by
  have hq' := hq.regular μ
  have hs (i : I) (ξ : Record K) := tame_sub_const (tame_centred hP ht.tame ht.nonneg hU i ξ) (c i)
  have hM (i : I) (_ : Record K) := tame_sub_const (hP.tame (hU i)) (c i)
  have hz := ht.tame_test hP
  have h1 := earlier_le (P := P) (k := l) (l := b) (ξ := ξ) (c := c)
    (m := fun η i => P.cond q μ b (fun _ => U i) η) hq' ht.tame hU
    (zero_le_one.trans hw) zero_le_two hlb (2*(r+1)) hg hW
  have h2 := (pair_project (P := P) (ξ := ξ) (c := c) hq hP hlb hb h ht hU r).trans
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
  set n := 2 * (r+1) with hn
  have hev : Even n := ⟨r+1, by omega⟩
  -- the two scalar products differ by at most one
  have h3 (ξ₁ : Record K) (ω₁ : Ω) (ξ₂ : Record K) (ω₂ : Ω) : ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
      (∑ i, (expected κ U i ω₁ - c i) * (expected κ U i ω₂ - c i)) ^ n ≤
        2 ^ n * (ζ ξ₁ ω₁ * ζ ξ₂ ω₂ * (∑ i, (centred κ e U i ξ₁ ω₁ - c i) *
          (centred κ e U i ξ₂ ω₂ - c i)) ^ n) + 2 ^ n * (1 * 1) := by
    rcases ht.indicator ξ₁ ω₁ with h4 | h4
    · simp [h4]
    rcases ht.indicator ξ₂ ω₂ with h5 | h5
    · simp [h5]
    have hcl (ξ : Record K) (ω : Ω) (h6 : ζ ξ ω = 1) :
        ∑ i, (centred κ e U i ξ ω - c i) ^ 2 ≤ 12 * L ∧
          ∑ i, (expected κ U i ω - c i) ^ 2 ≤ 12 * L ∧ ∑ i, ((expected κ U i ω - c i) -
            (centred κ e U i ξ ω - c i)) ^ 2 ≤ 6 * δ * L := by
      have := hP.prob ω
      obtain ⟨h7, h8⟩ := hζ ξ ω h6
      obtain ⟨a1, a2, a3⟩ := mean_close (ρ := κ ω) (ht.tame ξ) (ht.nonneg ξ) (he ξ) hU
        (ht.half ξ ω h6) h8
      have hsq (x : I → ℝ) (hx : ∑ i, x i ^ 2 ≤ 2 * L) : ∑ i, (x i - c i) ^ 2 ≤ 12 * L := by
        have h9 : ∑ i, (x i - c i) ^ 2 ≤ ∑ i, (2 * x i ^ 2 + 2 * c i ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + c i)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h9
        linarith
      refine ⟨hsq _ a1, hsq _ (a2.trans (by linarith)), ?_⟩
      simp only [sub_sub_sub_cancel_right]
      refine a3.trans ?_
      have h10 := mul_le_mul_of_nonneg_right h7 hL
      change (1 - ∫ ω', e ξ ω' ∂κ ω) * L ≤ δ * L at h10
      linarith
    obtain ⟨a1, -, a3⟩ := hcl ξ₁ ω₁ h4
    obtain ⟨-, b2, b3⟩ := hcl ξ₂ ω₂ h5
    have h6 := inner_close (a := 6 * δ * L) (b := 12 * L) (by positivity) (by nlinarith) a3 b3 b2 a1
    rw [h4, h5, one_mul, one_mul, one_mul]
    refine (hev.pow_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h6 n).trans ?_)
    refine (add_pow_le (abs_nonneg _) zero_le_one n).trans ?_
    rw [hev.pow_abs, one_pow, ← mul_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)) ?_
    exact add_nonneg (hev.pow_nonneg _) zero_le_one
  have t1 := tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq' n hz hz hM hM
  have t2 := tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq' n hz hz hs hs
  have i1 (a : ℝ) (ω₀ : Ω) {x : I → ℝ} (ξ₂ : Record K) := (((tame_const a).mul (hz ξ₂)).mul
    (tame_pow (tame_sum univ fun i _ => (tame_const (x i)).mul (hM i ξ₂)) n)).integrable (μ := μ)
  have h5 : P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
      (∑ i, (expected κ U i ω₁ - c i) * (expected κ U i ω₂ - c i)) ^ n) ξ ≤
        2 ^ n * P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
          (∑ i, (centred κ e U i ξ₁ ω₁ - c i) * (centred κ e U i ξ₂ ω₂ - c i)) ^ n) ξ + 2 ^ n := by
    have h6 : (2:ℝ) ^ n = P.cond q μ l (fun _ _ => (2:ℝ) ^ n) ξ := (P.cond_const hq' _).symm
    nth_rewrite 2 [h6]
    rw [Protocol.pair, Protocol.pair, ← P.cond_smul, ← P.cond_add hq'
      (fun ξ => (t2 ξ).integrable.const_mul _) fun _ => integrable_const _]
    refine P.cond_mono hq' (fun ξ => (t1 ξ).integrable)
      (fun ξ => ((t2 ξ).integrable.const_mul _).add (integrable_const _)) fun ξ₁ ω₁ => ?_
    have i2 (ξ₂ : Record K) := (((tame_const (ζ ξ₁ ω₁)).mul (hz ξ₂)).mul (tame_pow (tame_sum univ
      fun i _ => (tame_const (centred κ e U i ξ₁ ω₁ - c i)).mul (hs i ξ₂)) n)).integrable (μ := μ)
    refine (P.cond_mono hq' (fun ξ₂ => i1 _ ω₁ ξ₂)
      (fun ξ₂ => ((i2 ξ₂).const_mul (2 ^ n)).add (integrable_const (2 ^ n))) fun ξ₂ ω₂ => ?_).trans_eq
        ((P.cond_add hq' (fun ξ => (i2 ξ).const_mul (2 ^ n)) fun _ => integrable_const (2 ^ n)).trans
          (by rw [P.cond_smul, P.cond_const hq']))
    have h7 := h3 ξ₁ ω₁ ξ₂ ω₂
    rw [mul_one, mul_one] at h7
    exact h7
  refine h5.trans ?_
  have h7 : (w + 2) ^ (2 * n) ≤ (9 * w ^ 2) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  have h8 : (1:ℝ) ≤ (9 * w ^ 2) ^ n := one_le_pow₀ (by nlinarith)
  have h9 : (5:ℝ) ≤ 5 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (show 1 ≤ n by omega)
  have h10 : (90 * w ^ 2) ^ n = 2 ^ n * (5 ^ n * (9 * w ^ 2) ^ n) := by
    rw [← mul_pow, ← mul_pow]
    ring_nf
  rw [h10, ← mul_add_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h11 := mul_le_mul_of_nonneg_right h9 (zero_le_one.trans h8)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
