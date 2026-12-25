module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Exponential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Result

/-! The overlap estimate in the posterior law of a protocol: at every record a part of the
sample is deleted such that the overlaps of the rest are subgaussian. See
non-gaussianity/positive/coarse.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω]

/-- A coordinate as a linear function of the signals. -/
def coordinate (q : V → Ω → ℝ) (vec : I → V → ℝ) (i : I) (ω : Ω) : ℝ := ∑ x, vec i x * q x ω

/-- The sum of the coordinates with absolute values of the coefficients. -/
def absolute (q : V → Ω → ℝ) (vec : I → V → ℝ) (ω : Ω) : ℝ := ∑ i, ∑ x, |vec i x| * q x ω

/-- A part `e` of a law with subgaussian overlaps of the order `s` up to the power `n`. -/
structure Thinned (U : I → Ω → ℝ) (ρ : Measure Ω) (d s : ℝ) (n : ℕ) (e : Ω → ℝ) : Prop where
  measurable : Measurable e
  mem : ∀ ω, 0 ≤ e ω ∧ e ω ≤ 1
  lost : 1 - ∫ ω, e ω ∂ρ ≤ d
  overlap : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∫ ω, ∫ ω', e ω * e ω' *
    |∑ i, (U i ω - ∫ ω', U i ω' ∂ρ) * (U i ω' - ∫ ω', U i ω' ∂ρ)| ^ (2*r) ∂ρ ∂ρ ≤
      (s * Real.sqrt r) ^ (2*r)

open scoped Classical in
/-- A choice of the part which depends on the law only. -/
def pick (U : I → Ω → ℝ) (d s : ℝ) (n : ℕ) (ρ : Measure Ω) : Ω → ℝ :=
  if h : ∃ e, Thinned U ρ d s n e then h.choose else 0

omit [Fintype V] in
theorem pick_mem (U : I → Ω → ℝ) (d s : ℝ) (n : ℕ) (ρ : Measure Ω) :
    Measurable (pick U d s n ρ) ∧ ∀ ω, 0 ≤ pick U d s n ρ ω ∧ pick U d s n ρ ω ≤ 1 := by
  unfold pick
  split_ifs with h
  · exact ⟨h.choose_spec.measurable, h.choose_spec.mem⟩
  · exact ⟨measurable_const, fun ω => ⟨le_rfl, zero_le_one⟩⟩

omit [Fintype V] in
theorem pick_overlap (U : I → Ω → ℝ) (d : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (ρ : Measure Ω) (r : ℕ)
    (hr : 1 ≤ r) (hr' : r ≤ n) : ∫ ω, ∫ ω', pick U d s n ρ ω * pick U d s n ρ ω' *
      |∑ i, (U i ω - ∫ ω', U i ω' ∂ρ) * (U i ω' - ∫ ω', U i ω' ∂ρ)| ^ (2*r) ∂ρ ∂ρ ≤
        (s * Real.sqrt r) ^ (2*r) := by
  unfold pick
  split_ifs with h
  · exact h.choose_spec.overlap r hr hr'
  · simp only [Pi.zero_apply, zero_mul, integral_zero]
    positivity

omit [Fintype V] in
theorem tame_signal {q : V → Ω → ℝ} (hq : Signal q) (x : V) : Tame (q x) :=
  ⟨hq.measurable x, 1, hq.bounded x⟩

omit [Fintype I] in
theorem tame_coordinate {q : V → Ω → ℝ} (hq : Signal q) (vec : I → V → ℝ) (i : I) :
    Tame (coordinate q vec i) :=
  tame_sum _ fun x _ => (tame_const _).mul (tame_signal hq x)

theorem tame_absolute {q : V → Ω → ℝ} (hq : Signal q) (vec : I → V → ℝ) :
    Tame (absolute q vec) :=
  tame_sum _ fun _ _ => tame_sum _ fun x _ => (tame_const _).mul (tame_signal hq x)

theorem layer_screen : ∃ C ≥ (1:ℝ), ∀ {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω]
    {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ],
    Signal q → (∀ x y, Correlated q μ (q x) (q y)) → ∀ (b : ℕ) (vec : I → V → ℝ) (α β u : ℝ),
      0 < α → 0 < β → 1 ≤ u → (Fintype.card I : ℝ) ≤ Real.exp u →
        ∫ ω, Real.exp (|absolute q vec ω| / β) ∂μ ≤ 4 →
          (∀ i, ∫ ω, Real.exp (|coordinate q vec i ω| / α) ∂μ ≤ 4) → ∀ n : ℕ,
            ∃ e : Record K → Ω → ℝ, (∀ ξ, Measurable (e ξ)) ∧ (∀ ξ ω, 0 ≤ e ξ ω ∧ e ξ ω ≤ 1) ∧
              Known b e ∧ (P.total q μ fun ξ ω => 1 - e ξ ω) ≤
                C * (Fintype.card I + 1) * Real.exp (-u) ∧
                ∀ η, ∀ r, 1 ≤ r → r ≤ n → P.pair q μ b (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
                  |∑ i, (coordinate q vec i ω₁ - P.cond q μ b (fun _ => coordinate q vec i) η) *
                    (coordinate q vec i ω₂ - P.cond q μ b (fun _ => coordinate q vec i) η)| ^
                      (2*r)) η ≤ (C * α * β * u ^ (5/2:ℝ) * Real.sqrt r) ^ (2*r) := by
  obtain ⟨C₀, hC₀, H⟩ := reveal_overlap
  refine ⟨4 * C₀ + 4, by linarith, fun {V Ω I} _ _ _ {K} P q μ _ hq hc b vec α β u hα hβ hu hI hT hX
    n => ?_⟩
  classical
  have hq' := hq.regular μ
  let U := coordinate q vec
  let s := (4 * C₀ + 4) * α * β * u ^ (5/2:ℝ)
  let d := C₀ * Real.exp (-u)
  have hU := tame_coordinate hq vec
  have hs : 0 ≤ s := by positivity
  have hd : 0 ≤ d := by positivity
  have tT := tame_exp_abs (tame_absolute hq vec) β
  have tX (i : I) := tame_exp_abs (hU i) α
  let e (ξ : Record K) : Ω → ℝ := pick U d s n (posterior P q μ b ξ)
  have he (ξ : Record K) := pick_mem U d s n (posterior P q μ b ξ)
  have te (ξ : Record K) : Tame (e ξ) := ⟨(he ξ).1, 1, fun ω => by
    rw [abs_of_nonneg ((he ξ).2 ω).1]
    exact ((he ξ).2 ω).2⟩
  have hk : Known b e := known_posterior.comp (pick U d s n)
  -- outside the heavy records the overlap estimate applies
  have hthin (η : Record K) (h1 : P.cond q μ b (fun _ ω => Real.exp (|absolute q vec ω| / β)) η ≤
      Real.exp u) (h2 : ∀ i, P.cond q μ b (fun _ ω => Real.exp (|coordinate q vec i ω| / α)) η ≤
        Real.exp u) : ∃ e, Thinned U (posterior P q μ b η) d s n e := by
    have := probability_posterior (P := P) (k := b) (ξ := η) hq'
    rw [cond_eq_posterior hq' tT.integrable] at h1
    have h3 (i : I) := h2 i
    simp only [cond_eq_posterior hq' (tX _).integrable] at h3
    obtain ⟨e, e1, e2, e3, e4⟩ := H q (posterior P q μ b η) hq
      (fun x y => correlated_posterior hq' (hc x y) P b η) vec (2 * α) (2 * β) u (by positivity)
        (by positivity) hu hI ((centre_exp_le (tame_absolute hq vec) hβ).trans h1)
          (fun i => (centre_exp_le (hU i) hα).trans (h3 i)) n
    refine ⟨e, e1, e2, e3, fun r hr hr' => (e4 r hr hr').trans ?_⟩
    refine pow_le_pow_left₀ (by positivity) ?_ _
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h4 : 0 ≤ α * β * u ^ (5/2:ℝ) := by positivity
    calc _ = 4 * C₀ * (α * β * u ^ (5/2:ℝ)) := by ring
      _ ≤ (4 * C₀ + 4) * (α * β * u ^ (5/2:ℝ)) := by linarith
      _ = s := by ring
  refine ⟨e, fun ξ => (he ξ).1, fun ξ => (he ξ).2, hk, ?_, fun η r hr hr' => ?_⟩
  · let ξ₀ : Record K := fun _ => true
    let t : ℝ := Real.exp u
    let g₀ (η : Record K) : ℝ :=
      if t < P.cond q μ b (fun _ ω => Real.exp (|absolute q vec ω| / β)) η then 1 else 0
    let g (i : I) (η : Record K) : ℝ :=
      if t < P.cond q μ b (fun _ ω => Real.exp (|coordinate q vec i ω| / α)) η then 1 else 0
    have h0 : 0 ≤ (t)⁻¹ := (inv_pos.mpr (Real.exp_pos u)).le
    have m0 : P.mean q μ g₀ ≤ t⁻¹ * 4 := (markov_cond hq' tT.integrable
      (fun ω => (Real.exp_pos _).le) (Real.exp_pos u) b).trans (mul_le_mul_of_nonneg_left hT h0)
    have m1 (i : I) : P.mean q μ (g i) ≤ t⁻¹ * 4 := (markov_cond hq' (tX i).integrable
      (fun ω => (Real.exp_pos _).le) (Real.exp_pos u) b).trans
        (mul_le_mul_of_nonneg_left (hX i) h0)
    have n0 (η : Record K) : 0 ≤ g₀ η := by
      simp only [g₀]
      split_ifs <;> norm_num
    have n1 (i : I) (η : Record K) : 0 ≤ g i η := by
      simp only [g]
      split_ifs <;> norm_num
    have h1 (η : Record K) : P.cond q μ b (fun ξ ω => 1 - e ξ ω) η ≤ (d + g₀ η) + ∑ i, g i η := by
      have := probability_posterior (P := P) (k := b) (ξ := η) hq'
      have hsum : 0 ≤ ∑ i, g i η := Finset.sum_nonneg fun i _ => n1 i η
      have h2 : P.cond q μ b (fun ξ ω => 1 - e ξ ω) η ≤ 1 :=
        P.cond_le hq' (fun ξ => (tame_sub (tame_const 1) (te ξ)).integrable) fun ξ ω => by
          linarith [((he ξ).2 ω).1]
      by_cases h3 : t < P.cond q μ b (fun _ ω => Real.exp (|absolute q vec ω| / β)) η
      · have h4 : g₀ η = 1 := ite_eq_left h3
        linarith
      by_cases h5 : ∃ i, t < P.cond q μ b (fun _ ω => Real.exp (|coordinate q vec i ω| / α)) η
      · obtain ⟨i, hi⟩ := h5
        have h6 : g i η = 1 := ite_eq_left hi
        have h7 := Finset.single_le_sum (fun j _ => n1 j η) (mem_univ i)
        linarith [n0 η]
      push Not at h5
      have hex := hthin η (not_lt.mp h3) h5
      have h8 : e η = hex.choose := dite_eq_left hex
      have h9 : P.cond q μ b (fun ξ ω => 1 - e ξ ω) η = 1 - ∫ ω, e η ω ∂(posterior P q μ b η) := by
        have h10 : P.cond q μ b (fun ξ ω => 1 - e ξ ω) η =
            P.cond q μ b (fun _ ω => 1 - e η ω) η := P.cond_congr fun ξ' h' ω => by
          rw [hk η ξ' (mem_block.mp h')]
        rw [h10, cond_eq_posterior hq' (tame_sub (tame_const 1) (te η)).integrable,
          integral_sub (integrable_const 1) (te η).integrable]
        simp
      rw [h9, h8]
      have h11 := hex.choose_spec.lost
      linarith [n0 η]
    rw [P.total_eq hq' _ ξ₀, ← P.cond_cond hq' (Nat.zero_le b)]
    refine (P.cond_mono hq' (fun _ => integrable_const _) (fun _ => integrable_const _)
      fun η _ => h1 η).trans ?_
    rw [P.cond_add (Φ := fun η _ => d + g₀ η) hq' (fun _ => integrable_const _)
      (fun _ => integrable_const _), P.cond_add (Φ := fun _ _ => d) hq'
        (fun _ => integrable_const _) (fun _ => integrable_const _), P.cond_const hq',
      P.cond_sum (Φ := fun i η _ => g i η) hq' _ fun _ _ _ => integrable_const _]
    simp only [Protocol.mean, P.total_eq hq' _ ξ₀] at m0 m1
    have h12 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => m1 i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h12
    have h13 : t⁻¹ = Real.exp (-u) := (Real.exp_neg u).symm
    rw [h13] at m0 h12
    have h14 : 0 ≤ (Fintype.card I : ℝ) * Real.exp (-u) := by positivity
    have h15 : 0 ≤ C₀ * ((Fintype.card I : ℝ) * Real.exp (-u)) := by positivity
    have h16 : 0 ≤ C₀ * Real.exp (-u) := hd
    simp only [d]
    nlinarith
  · have := probability_posterior (P := P) (k := b) (ξ := η) hq'
    have h1 := pick_overlap U d hs n (posterior P q μ b η) r hr hr'
    have hm (i : I) : ∫ ω, U i ω ∂(posterior P q μ b η) = P.cond q μ b (fun _ => U i) η :=
      (cond_eq_posterior hq' (hU i).integrable).symm
    simp only [hm] at h1
    refine le_trans (le_of_eq ?_) h1
    have t1 (ω₁ : Ω) (c : I → ℝ) : Tame fun ω₂ => e η ω₁ * e η ω₂ *
        |∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)| ^ (2*r) := by
      have h2 := tame_pow (tame_sum univ fun i _ => (tame_const (U i ω₁ - c i)).mul
        (tame_sub_const (hU i) (c i))) (2*r)
      have h3 (ω₂ : Ω) : |∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)| ^ (2*r) =
        (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r) := (even_two_mul r).pow_abs _
      simp only [h3]
      exact ((tame_const _).mul (te η)).mul h2
    have h2 (ξ₁ : Record K) (h₁ : ξ₁ ∈ block b η) (ω₁ : Ω) : P.cond q μ b (fun ξ₂ ω₂ =>
        e ξ₁ ω₁ * e ξ₂ ω₂ * |∑ i, (U i ω₁ - P.cond q μ b (fun _ => U i) η) *
          (U i ω₂ - P.cond q μ b (fun _ => U i) η)| ^ (2*r)) η =
        ∫ ω₂, e η ω₁ * e η ω₂ * |∑ i, (U i ω₁ - P.cond q μ b (fun _ => U i) η) *
          (U i ω₂ - P.cond q μ b (fun _ => U i) η)| ^ (2*r) ∂(posterior P q μ b η) := by
      rw [← cond_eq_posterior hq' (t1 ω₁ _).integrable, ← hk η ξ₁ (mem_block.mp h₁)]
      exact P.cond_congr fun ξ₂ h₂ ω₂ => by rw [hk η ξ₂ (mem_block.mp h₂)]
    have h3 := P.cond_congr (q := q) (μ := μ) (k := b) (ξ := η) h2
    refine h3.trans ?_
    refine cond_eq_posterior hq' ?_
    have h4 := tame_cond_pow (P := P) (l := b) (ξ := η) (μ := μ) hq' (2*r) te te
      (fun i _ => tame_sub_const (hU i) (P.cond q μ b (fun _ => U i) η))
      (fun i _ => tame_sub_const (hU i) (P.cond q μ b (fun _ => U i) η)) η
    refine h4.integrable.congr (ae_of_all _ fun ω₁ => ?_)
    have h5 := h2 η self_mem_block ω₁
    simp only [(even_two_mul r).pow_abs] at h5 ⊢
    exact h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
