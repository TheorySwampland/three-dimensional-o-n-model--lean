module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition

/-! The third moment in the mark measure of endpoint/fusion.md. The grid
estimate is linear in the cost of three separated visits. The elementary
Young inequality retains the actual mass in the first moment estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter MeasureTheory NonGaussian

private theorem cubic (ρ : Slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {E : ℝ},
      0 < r → Y ⊆ box r → 0 ≤ E → NearLeg.MarkedLaw μ w Y 3 r ρ.val E →
      (∫ s, (∑ y ∈ Y, w y s)^3 ∂μ) ≤ K * E * (r:ℝ)^((3-ρ.val)*3) := by
  obtain ⟨L,C,h⟩ := NearLeg.exists_scale (m := 3) (ρ := ρ.val)
    (by norm_num; linarith only [ρ.property.2])
  have hL : 0 < L := lt_of_lt_of_le (by decide) h.two
  have hC := h.pos
  refine ⟨C * (L:ℝ)^((3-ρ.val)*3),by positivity,?_⟩
  intro Ω _ μ _ w Y r E hr hY hE hμ
  apply le_of_tendsto' (hμ.tendsto_moment 3)
  intro n
  simpa only [Nat.cast_ofNat] using
    h.box_power (by decide) hE (hμ.average_mono n) (hμ.rounded n) hr hY

private theorem power_cancel (ρ : Slope) {r : ℕ} (hr : 0 < r) (U : ℝ) :
    ((r:ℝ)^ρ.val * U)^3 * (r:ℝ)^((3-ρ.val)*3) = ((r:ℝ)^3 * U)^3 := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [show (3-ρ.val)*3 = (3-ρ.val)*(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast hr'.le,← mul_pow,mul_right_comm _ U,← Real.rpow_add hr',
    show ρ.val + (3-ρ.val) = 3 by ring, Real.rpow_ofNat]

/-- A pointwise Young estimate for a nonnegative sum of marks. The
coefficient of the third moment may be taken arbitrarily small. -/
private theorem split {t S α : ℝ} (ht : 0 ≤ t) (hS : 0 < S) (ha : 0 < α) :
    t ≤ (1 + 1/α) * S + (α / S^2) * t^3 := by
  rcases le_total t ((1 + 1/α) * S) with h|h
  · exact le_add_of_le_of_nonneg h (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hs : S ≤ t := (le_mul_of_one_le_left hS.le
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/α))).trans h
  have hu : S ≤ α * t := by
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul] at h
    exact (div_le_iff₀' ha).mp ((le_add_of_nonneg_left hS.le).trans h)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hu hs hS.le (by positivity)) ht).trans_eq
    (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {E : ℝ}

private theorem moment_integrable {q : ℝ} (hm : NearLeg.MarkedLaw μ w Y 3 r q E) :
    Integrable (fun s => (∑ y ∈ Y, w y s)^3) μ := by
  refine (integrable_const ((Y.card:ℝ)^3)).mono'
    ((Y.measurable_sum hm.measurable).pow_const 3).aestronglyMeasurable ?_
  filter_upwards with s
  have hp : 0 ≤ ∑ y ∈ Y, w y s := Finset.sum_nonneg fun y hy => (hm.bound y hy s).1
  rw [Real.norm_of_nonneg (pow_nonneg hp _)]
  apply pow_le_pow_left₀ hp
  simpa only [nsmul_eq_mul,mul_one] using Y.sum_le_card_nsmul
    (fun y => w y s) 1 (fun y hy => (hm.bound y hy s).2)

private theorem first_integral {q : ℝ} (hm : NearLeg.MarkedLaw μ w Y 3 r q E)
    {S α : ℝ} (hS : 0 < S) (ha : 0 < α) :
    (∑ y ∈ Y, ∫ s, w y s ∂μ) ≤ μ.real Set.univ * ((1 + 1/α) * S) +
      (α / S^2) * (∫ s, (∑ y ∈ Y, w y s)^3 ∂μ) := by
  have hi (y : Site) (hy : y ∈ Y) : Integrable (w y) μ := by
    refine (integrable_const (1:ℝ)).mono' (hm.measurable y hy).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hm.bound y hy s).1]
    exact (hm.bound y hy s).2
  have hb := integral_mono (integrable_finsetSum Y hi)
    ((integrable_const ((1 + 1/α) * S)).add ((moment_integrable hm).const_mul (α / S^2)))
    (fun s => split (Finset.sum_nonneg fun y hy => (hm.bound y hy s).1) hS ha)
  simpa only [Pi.add_apply,integral_finsetSum Y hi,
    integral_add (integrable_const _) ((moment_integrable hm).const_mul _),
    integral_const,smul_eq_mul,integral_const_mul] using hb

/-- Linearize Hölder at a prescribed error. Here H is the actual mass of
the marked law up to a fixed factor. In particular the small-error term
uses the outer mass T, and the coefficient of H is independent of it. -/
theorem first_bound_at (ρ : Slope) {D d ε : ℝ} (hD : 0 < D) (hd : 0 < d) (he : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {T U H : ℝ},
      0 < r → Y ⊆ box r → 0 < T → 0 < U → d ≤ (r:ℝ)^ρ.val*U →
      μ.real Set.univ ≤ H →
      NearLeg.MarkedLaw μ w Y 3 r ρ.val (max (D * T * ((r:ℝ)^ρ.val * U)^3) H) →
      (∑ y ∈ Y, ∫ s, w y s ∂μ) ≤ ((r:ℝ)^3 * U) * (F * H + ε * T) := by
  obtain ⟨K,hK,hk⟩ := cubic ρ
  let α := ε / (K * D)
  have ha : 0 < α := by unfold α; positivity
  have hid : α * K * D = ε := by unfold α; field_simp
  refine ⟨(1 + 1/α) + α * K / d^3,by positivity,?_⟩
  intro Ω _ μ _ w Y r T U H hr hY hT hU hl hmass hm
  have hH : 0 ≤ H := measureReal_nonneg.trans hmass
  let V := (r:ℝ)^ρ.val * U
  let S := (r:ℝ)^3 * U
  have hV : 0 < V := hd.trans_le hl
  have hS : 0 < S := by unfold S; positivity
  have hv : max (D * T * V^3) H ≤ (D*T + H / d^3) * V^3 := by
    rw [add_mul]
    refine max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_of_le (by positivity) ?_)
    exact (div_mul_cancel₀ H (pow_pos hd 3).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hl _) (by positivity))
  have hc : (∫ s, (∑ y ∈ Y, w y s)^3 ∂μ) ≤ K * (D*T + H/d^3) * S^3 := by
    refine (hk hr hY (le_max_of_le_right hH) hm).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hK.le)
      (by positivity : 0 ≤ (r:ℝ)^((3-ρ.val)*3))).trans_eq ?_
    rw [mul_assoc K, mul_assoc (D*T + H/d^3),show V^3 * (r:ℝ)^((3-ρ.val)*3) =
      S^3 from power_cancel ρ hr U,mul_assoc]
  refine (first_integral hm hS ha).trans ((add_le_add
    (mul_le_mul_of_nonneg_right hmass (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq ?_)
  change H * ((1+1/α)*S) + α / S^2 * (K * (D*T + H/d^3) * S^3) =
    S * (((1+1/α) + α*K/d^3)*H + ε*T)
  rw [← hid]
  field_simp
  ring

/-- The original two-scale estimate uses charge exponent 7/4. -/
theorem first_bound {D d ε : ℝ} (hD : 0 < D) (hd : 0 < d) (he : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {T U H : ℝ},
      0 < r → Y ⊆ box r → 0 < T → 0 < U → d ≤ (r:ℝ)^(7/4:ℝ)*U →
      μ.real Set.univ ≤ H →
      NearLeg.MarkedLaw μ w Y 3 r (7/4) (max (D * T * ((r:ℝ)^(7/4:ℝ) * U)^3) H) →
      (∑ y ∈ Y, ∫ s, w y s ∂μ) ≤ ((r:ℝ)^3 * U) * (F * H + ε * T) :=
  first_bound_at Slope.base hD hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
