module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Coefficient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Maximum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Variation

/-! A protocol which reads every signal many times with a small constant gain, and the
records on which the posterior means have a small variation. The first section of
non-gaussianity/positive/coarse.md, with finitely many reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [Fintype V] [MeasurableSpace Ω] {K : ℕ} {q : V → Ω → ℝ} {μ : Measure Ω}
  {W : V → ℝ} {b u ε g : ℝ} {n : ℕ}

/-- A protocol with the constant gain `g`. -/
def sweep (site : Fin K → V) (g : ℝ) (h : 0 ≤ g) (h' : g ≤ 1/2) : Protocol V K where
  site := site
  gain _ _ := g
  nonneg _ _ := h
  le_half _ _ := h'
  adapted _ := known_const g

open scoped Classical in
/-- The records `E` lose little mass, the reports determine the signals, and on `E` the
posterior means of all combinations dominated by `W` have Gaussian moments. -/
structure Revealed (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (W : V → ℝ)
    (E : Record K → Prop) (B ε m : ℝ) (n : ℕ) : Prop where
  lost : ∑ ξ with ¬E ξ, P.law q μ (fun _ _ => 1) ξ ≤ m
  close : ∀ x, (P.total q μ fun ξ ω => (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) ≤ ε
  moment : ∀ θ > 0, ∀ v : V → ℝ, (∀ x, |v x| ≤ θ * W x) → ∀ r : ℕ, 1 ≤ r → r ≤ n →
    ∑ ξ with E ξ, P.law q μ (fun _ _ => 1) ξ *
      (P.cond q μ K (fun _ => read q v) ξ - ∫ ω, read q v ω ∂μ) ^ (2*r) ≤ (192 * θ * B * √r) ^ (2*r)

variable [IsProbabilityMeasure μ]

open scoped Classical in
/-- The records on which the posterior means of `W` or their variation are large. -/
theorem lost_le {P : Protocol V K} (hq : Regular q μ)
    (hW : ∀ x, 0 ≤ W x) (hb : 0 < b) (hu : 1 ≤ u) (hg : ∀ i ξ, P.gain i ξ ≤ g)
    (hg' : g * ∑ x, W x ≤ 3 * b / 16) (hc : ∀ x y, Correlated q μ (q x) (q y))
    (he : Integrable (fun ω => Real.exp (|read q W ω - ∫ ω', read q W ω' ∂μ| / b)) μ)
    (hT : ∫ ω, Real.exp (|read q W ω - ∫ ω', read q W ω' ∂μ| / b) ∂μ ≤ Real.exp u)
    {E : Record K → Prop} (hE : ∀ ξ, (∀ k ≤ K, |partialSum (shift P q μ W) k ξ| < 3 * b * u) →
      ∑ i, rate P q μ W i ξ ≤ 36 * b ^ 2 * u ^ 3 → E ξ) :
    ∑ ξ with ¬E ξ, P.law q μ (fun _ _ => 1) ξ ≤ 3 * Real.exp (-(2 * u)) := by
  have hw := P.law_nonneg hq fun _ _ => zero_le_one
  have hu0 : 0 < u := by linarith
  set m := ∫ ω, read q W ω ∂μ
  have hi := integrable_read hq W
  have h0 (ω : Ω) : |(read q W ω - m) * b⁻¹| = |read q W ω - m| / b := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb), div_eq_mul_inv]
  have h1 := maximum_tail (P := P) (s := 3 * u) (F := fun ω => (read q W ω - m) * b⁻¹) hq
    ((hi.sub (integrable_const m)).mul_const _) (by simpa only [h0] using he)
  simp only [h0] at h1
  have h2 (k : ℕ) (ξ : Record K) : P.cond q μ k (fun _ ω => (read q W ω - m) * b⁻¹) ξ =
      (P.cond q μ k (fun _ => read q W) ξ - m) * b⁻¹ := by
    simp only [mul_comm _ b⁻¹]
    rw [P.cond_smul, P.cond_sub hq (fun _ => hi) fun _ => integrable_const _, P.cond_const hq]
  have h3 := variation_tail (s := 36 * b ^ 2 * u ^ 3) (r := 3 * b * u) hw
    (P.cond_difference hq fun _ => read q W) (known_rate (P := P) (q := q) (μ := μ) (W := W))
    (fun _ _ => sq_nonneg _) (rate_le hq) (by positivity) fun i ξ => by
      refine ((bounded_shift (θ := 1) hq hc zero_le_one hW
        (fun x => by rw [one_mul, abs_of_nonneg (hW x)]) hg).bound i ξ).trans ?_
      nlinarith
  have h4 : 36 * b ^ 2 * u ^ 3 / (2 * (3 * b * u) ^ 2) = 2 * u := by
    field_simp
    ring
  rw [sum_law hq, mul_one, h4] at h3
  have h5 : Real.exp (-(3 * u)) * Real.exp u = Real.exp (-(2 * u)) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 := h1.trans ((mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le).trans_eq h5)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun ξ hξ => ?_) fun ξ _ _ => hw ξ).trans
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun ξ _ => hw ξ)).trans_eq
      Finset.sum_union_inter |>.trans ((add_le_add h6 h3).trans_eq (by ring)))
  rw [Finset.mem_union, mem_filter_univ, mem_filter_univ]
  have h7 := (mem_filter_univ _).mp hξ
  by_cases h8 : ∀ k ≤ K, |partialSum (shift P q μ W) k ξ| < 3 * b * u
  · exact Or.inr ⟨h8, not_le.mp fun h => h7 (hE ξ h8 h)⟩
  · push Not at h8
    obtain ⟨k, hk, h9⟩ := h8
    refine Or.inl ⟨k, hk, ?_⟩
    rw [partialSum_shift hq hk] at h9
    rw [h2, abs_mul, abs_of_pos (inv_pos.mpr hb), ← div_eq_mul_inv, le_div_iff₀ hb]
    linarith

/-- There are protocols with a small gain which reveal the signals. -/
theorem exists_close (hq : Regular q μ) (hε : 0 < ε) (hg : 0 < g) (hg' : g ≤ 1/2) :
    ∃ (K : ℕ) (P : Protocol V K), (∀ i ξ, P.gain i ξ ≤ g) ∧
      ∀ x, (P.total q μ fun ξ ω => (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) ≤ ε := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / (g * ε) ^ 2)
  obtain ⟨K, ⟨f⟩⟩ : ∃ K, Nonempty (Fin K ≃ V × Fin M) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  refine ⟨K, sweep (fun i => (f i).1) g hg.le hg', fun _ _ => le_rfl, fun x => ?_⟩
  have h1 : M ≤ #{i | (sweep (fun i => (f i).1) g hg.le hg').site i = x} := by
    have h2 := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin M)))
      (t := univ.filter fun i => (f i).1 = x) (fun j => f.symm (x, j))
      (fun j _ => by simp) fun j _ j' _ h => by simpa using h
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h3 := total_centre_le hq (g := g) (fun _ _ => rfl) h1
  by_contra! h4
  have h5 := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h4 hg) (by positivity) two_ne_zero
  have h6 : 1 ≤ M * (g * ε) ^ 2 := (div_le_iff₀ (by positivity)).mp hM
  have h7 : (0:ℝ) < M := by
    by_contra! h8
    nlinarith [sq_nonneg (g * ε)]
  linarith [mul_lt_mul_of_pos_left h5 h7]

open scoped Classical in
/-- The moments on the records with a small variation. -/
theorem moment_revealed {P : Protocol V K} (hq : Regular q μ) (hW : ∀ x, 0 ≤ W x) (hb : 0 < b)
    (hu : 1 ≤ u) (hg : ∀ i ξ, P.gain i ξ ≤ g) (hg0 : 0 ≤ g)
    (hg' : g * (∑ x, W x) * (n + 1) ≤ 3 * b / 16) (hc : ∀ x y, Correlated q μ (q x) (q y))
    {θ : ℝ} (hθ : 0 < θ) {v : V → ℝ} (hv : ∀ x, |v x| ≤ θ * W x) {r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) {E : Record K → Prop}
    (hE : ∀ ξ, E ξ → ∑ i, rate P q μ W i ξ ≤ 36 * b ^ 2 * u ^ 3) :
    ∑ ξ with E ξ, P.law q μ (fun _ _ => 1) ξ *
      (P.cond q μ K (fun _ => read q v) ξ - ∫ ω, read q v ω ∂μ) ^ (2*r) ≤
        (192 * θ * (b * (u * √u)) * √r) ^ (2*r) := by
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  set L := ∑ x, W x
  have hs := Real.sq_sqrt hu0.le
  have hs1 : 1 ≤ √u := Real.one_le_sqrt.mpr hu
  have hσ : √(r:ℝ) * (4 * θ * (g * L)) ≤ 24 * θ * (b * (u * √u)) := by
    have h3 : √(r:ℝ) ≤ n + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by
      have : (r:ℝ) ≤ n := by exact_mod_cast hrn
      nlinarith⟩
    have h4 : √(r:ℝ) * (4 * θ * (g * L)) ≤ (n + 1) * (4 * θ * (g * L)) := by gcongr
    have h5 : 1 ≤ u * √u := one_le_mul_of_one_le_of_one_le hu hs1
    have h6 := mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 4 * θ)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ θ * b)
    have : 0 < θ * b := by positivity
    linarith
  have h2 := moment_le (bounded_shift hq hc hθ.le hW hv hg) hr (by positivity) hσ (E := E)
    fun ξ hξ => by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hE ξ hξ) (sq_nonneg _)).trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs]
      ring
  simp only [partialSum_shift hq le_rfl] at h2
  rw [sum_law hq, mul_one] at h2
  refine h2.trans_eq ?_
  congr 1
  ring

/-- There are protocols which reveal the signals with a controlled variation. -/
theorem exists_revealed (hq : Regular q μ) (hc : ∀ x y, Correlated q μ (q x) (q y))
    (hW : ∀ x, 0 ≤ W x) (hb : 0 < b) (hu : 1 ≤ u) (hε : 0 < ε) (n : ℕ)
    (he : Integrable (fun ω => Real.exp (|read q W ω - ∫ ω', read q W ω' ∂μ| / b)) μ)
    (hT : ∫ ω, Real.exp (|read q W ω - ∫ ω', read q W ω' ∂μ| / b) ∂μ ≤ Real.exp u) :
    ∃ (K : ℕ) (P : Protocol V K) (E : Record K → Prop),
      Revealed P q μ W E (b * (u * √u)) ε (3 * Real.exp (-(2 * u))) n := by
  have hL : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  obtain ⟨g, hg0, hg2, hg1⟩ : ∃ g > 0, g ≤ 1/2 ∧ g * (∑ x, W x) * (n + 1) ≤ 3 * b / 16 := by
    refine ⟨min (1/2) (3 * b / (16 * ((∑ x, W x + 1) * (n + 1)))),
      lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right
      zero_le_one) hL (by positivity)) (by positivity)).trans_eq ?_
    field_simp
  have hg3 : g * ∑ x, W x ≤ 3 * b / 16 := by
    have : 0 ≤ g * (∑ x, W x) * n := by positivity
    linarith
  obtain ⟨K, P, hP, h1⟩ := exists_close (V := V) hq hε hg0 hg2
  exact ⟨K, P, fun ξ => (∀ k ≤ K, |partialSum (shift P q μ W) k ξ| < 3 * b * u) ∧
    ∑ i, rate P q μ W i ξ ≤ 36 * b ^ 2 * u ^ 3,
    lost_le hq hW hb hu hP hg3 hc he hT fun _ h h' => ⟨h, h'⟩, h1, fun θ hθ v hv r hr hrn =>
    moment_revealed hq hW hb hu hP hg0.le hg1 hc hθ hv hr hrn fun ξ hξ => hξ.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
