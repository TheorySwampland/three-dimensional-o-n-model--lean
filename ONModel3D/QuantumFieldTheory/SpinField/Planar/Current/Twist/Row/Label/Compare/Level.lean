module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.First

/-! Choose an odd number of moving marks so that their power
sum absorbs the extra distinguished mark. Young's inequality then
bounds their first moment with any prescribed error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open Filter MeasureTheory NonGaussian

structure Level (ρ : ℝ) where
  m : ℕ
  e : ℝ
  odd : Odd m
  large : 3 ≤ m
  bound : ρ ≤ e
  balance : ρ * (↑(m+1:ℕ):ℝ) = e * m
  gain : 3 < (3-e)*m

variable {ρ : ℝ}

theorem level (hp : 0 ≤ ρ) (hh : ρ < 3) : Nonempty (Level ρ) := by
  obtain ⟨m,hm,hm',_,ha⟩ := NearLeg.exists_order
    (show (3+ρ)/2 < 3 by linarith only [hh]) 1
  have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  let e := ρ * (↑(m+1:ℕ):ℝ) / m
  have he : ρ * (↑(m+1:ℕ):ℝ) = e * m := (div_mul_cancel₀ _ h₀.ne').symm
  refine ⟨m,e,hm,hm',?_,he,?_⟩
  · apply le_of_mul_le_mul_right _ h₀
    rw [← he,Nat.cast_add,Nat.cast_one]
    linarith only [hp]
  rw [sub_mul,← he,Nat.cast_add,Nat.cast_one]
  linarith only [ha,hh]

variable (p : Level ρ)

private theorem moment :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {E : ℝ},
      0 < r → Y ⊆ box r → 0 ≤ E → NearLeg.MarkedLaw μ w Y p.m r p.e E →
      (∫ s, (∑ y ∈ Y, w y s)^p.m ∂μ) ≤ K * E * (r:ℝ)^((3-p.e)*(p.m:ℝ)) := by
  obtain ⟨L,C,h⟩ := NearLeg.exists_scale p.gain
  have hm := p.large
  have hL : 0 < L := lt_of_lt_of_le (by decide) h.two
  have hC := h.pos
  refine ⟨C * (L:ℝ)^((3-p.e)*(p.m:ℝ)),by positivity,?_⟩
  intro Ω _ μ _ w Y r E hr hY hE hμ
  apply le_of_tendsto' (hμ.tendsto_moment p.m)
  intro n
  exact h.box_power (by omega) hE (hμ.average_mono n) (hμ.rounded n) hr hY

private theorem power_cancel {r : ℕ} (hr : 0 < r) (U : ℝ) :
    ((r:ℝ)^p.e * U)^p.m * (r:ℝ)^((3-p.e)*(p.m:ℝ)) = ((r:ℝ)^3 * U)^p.m := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [Real.rpow_mul_natCast hr'.le,← mul_pow,mul_right_comm _ U,← Real.rpow_add hr',
    show p.e + (3-p.e) = 3 by ring, Real.rpow_ofNat]

/-- A pointwise Young estimate for a nonnegative sum of marks. The
coefficient of the highest moment may be taken arbitrarily small. -/
private theorem split {t S α : ℝ} (ht : 0 ≤ t) (hS : 0 < S) (ha : 0 < α) :
    t ≤ (1 + 1/α) * S + (α / S^(p.m-1)) * t^p.m := by
  rcases le_total t ((1 + 1/α) * S) with h|h
  · exact le_add_of_le_of_nonneg h (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hs : S ≤ t := (le_mul_of_one_le_left hS.le
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/α))).trans h
  have hu : S ≤ α * t := by
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul] at h
    exact (div_le_iff₀' ha).mp ((le_add_of_nonneg_left hS.le).trans h)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hn := p.large
  have hm := mul_le_mul hu (pow_le_pow_left₀ hS.le hs (p.m-2)) (by positivity) (by positivity)
  have h₁ : S^(p.m-1) = S * S^(p.m-2) := by
    rw [show p.m-1 = p.m-2+1 by omega,pow_succ']
  have h₂ : t^p.m = t * (t * t^(p.m-2)) := by
    rw [← pow_succ',← pow_succ',show p.m-2+1+1 = p.m by omega]
  rw [h₁,h₂]
  exact (mul_le_mul_of_nonneg_left hm ht).trans_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {E : ℝ}

private theorem moment_integrable {q : ℝ} (hm : NearLeg.MarkedLaw μ w Y p.m r q E) :
    Integrable (fun s => (∑ y ∈ Y, w y s)^p.m) μ := by
  refine (integrable_const ((Y.card:ℝ)^p.m)).mono'
    ((Y.measurable_sum hm.measurable).pow_const p.m).aestronglyMeasurable ?_
  filter_upwards with s
  have hp : 0 ≤ ∑ y ∈ Y, w y s := Finset.sum_nonneg fun y hy => (hm.bound y hy s).1
  rw [Real.norm_of_nonneg (pow_nonneg hp _)]
  apply pow_le_pow_left₀ hp
  simpa only [nsmul_eq_mul,mul_one] using Y.sum_le_card_nsmul
    (fun y => w y s) 1 (fun y hy => (hm.bound y hy s).2)

private theorem first_integral {q : ℝ} (hm : NearLeg.MarkedLaw μ w Y p.m r q E)
    {S α : ℝ} (hS : 0 < S) (ha : 0 < α) :
    (∑ y ∈ Y, ∫ s, w y s ∂μ) ≤ μ.real Set.univ * ((1 + 1/α) * S) +
      (α / S^(p.m-1)) * (∫ s, (∑ y ∈ Y, w y s)^p.m ∂μ) := by
  have hi (y : Site) (hy : y ∈ Y) : Integrable (w y) μ := by
    refine (integrable_const (1:ℝ)).mono' (hm.measurable y hy).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hm.bound y hy s).1]
    exact (hm.bound y hy s).2
  have hb := integral_mono (integrable_finsetSum Y hi)
    ((integrable_const ((1 + 1/α) * S)).add ((moment_integrable p hm).const_mul (α / S^(p.m-1))))
    (fun s => split p (Finset.sum_nonneg fun y hy => (hm.bound y hy s).1) hS ha)
  simpa only [Pi.add_apply,integral_finsetSum Y hi,
    integral_add (integrable_const _) ((moment_integrable p hm).const_mul _),
    integral_const,smul_eq_mul,integral_const_mul] using hb

/-- Linearize Hölder at a prescribed error. Here H is the actual mass of
the marked law up to a fixed factor. In particular the small-error term
uses the outer mass T, and the coefficient of H is independent of it. -/
theorem first_bound {D d ε : ℝ} (hD : 0 < D) (hd : 0 < d) (he : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {w : Site → Ω → ℝ} {Y : Finset Site} {r : ℕ} {T U H : ℝ},
      0 < r → Y ⊆ box r → 0 < T → 0 < U → d ≤ (r:ℝ)^p.e*U →
      μ.real Set.univ ≤ H →
      NearLeg.MarkedLaw μ w Y p.m r p.e (max (D * T * ((r:ℝ)^p.e * U)^p.m) H) →
      (∑ y ∈ Y, ∫ s, w y s ∂μ) ≤ ((r:ℝ)^3 * U) * (F * H + ε * T) := by
  obtain ⟨K,hK,hk⟩ := moment p
  let α := ε / (K * D)
  have ha : 0 < α := by unfold α; positivity
  have hid : α * K * D = ε := by unfold α; field_simp
  refine ⟨(1 + 1/α) + α * K / d^p.m,by positivity,?_⟩
  intro Ω _ μ _ w Y r T U H hr hY hT hU hl hmass hm
  have hH : 0 ≤ H := measureReal_nonneg.trans hmass
  let V := (r:ℝ)^p.e * U
  let S := (r:ℝ)^3 * U
  have hV : 0 < V := hd.trans_le hl
  have hS : 0 < S := by unfold S; positivity
  have hv : max (D * T * V^p.m) H ≤ (D*T + H / d^p.m) * V^p.m := by
    rw [add_mul]
    refine max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_of_le (by positivity) ?_)
    exact (div_mul_cancel₀ H (pow_pos hd p.m).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hl _) (by positivity))
  have hc : (∫ s, (∑ y ∈ Y, w y s)^p.m ∂μ) ≤ K * (D*T + H/d^p.m) * S^p.m := by
    refine (hk hr hY (le_max_of_le_right hH) hm).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hK.le)
      (by positivity : 0 ≤ (r:ℝ)^((3-p.e)*(p.m:ℝ)))).trans_eq ?_
    rw [mul_assoc K, mul_assoc (D*T + H/d^p.m),show V^p.m * (r:ℝ)^((3-p.e)*(p.m:ℝ)) =
      S^p.m from power_cancel p hr U,mul_assoc]
  refine (first_integral p hm hS ha).trans ((add_le_add
    (mul_le_mul_of_nonneg_right hmass (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq ?_)
  change H * ((1+1/α)*S) + α / S^(p.m-1) * (K * (D*T + H/d^p.m) * S^p.m) =
    S * (((1+1/α) + α*K/d^p.m)*H + ε*T)
  have hn := p.large
  have hs : S^p.m = S^(p.m-1)*S := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p.m)]
  rw [← hid,hs]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
end
