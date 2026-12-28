module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Upper

/-! The heated two-colour experiment supplies both wall estimates for
shrinking dipoles. Each ratio is fixed before passing to the row limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
  {C M K Δ p : ℝ} {n : ℕ}

theorem small_radius (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0)) (j : ℕ) :
    ∀ᶠ i in atTop, 1 ≤ r i ∧ r i ≤ ((2:ℝ)^j)⁻¹ * S i := by
  filter_upwards [hS.eventually_gt_atTop 0, hs.eventually_lt_const
    (show 0 < ((2:ℝ)^j)⁻¹ by positivity)] with i hi hu
  exact ⟨hr i, (div_le_iff₀ hi).mp hu.le⟩

theorem Rate.highEvent (h : Rate L S Δ K n) (hK : 1 ≤ K)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hM : 0 < M)
    (G : ℝ → ℝ) (hH : H.Inside) (hS : Tendsto S atTop atTop)
    (hr : ∀ i, 1 ≤ r i) (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hz : ∀ i, 0 < z i) (j : ℕ) :
    HighEvent (Row.state ∘ L) (layer L G H r S z j 1)
      (fun k => back L G H r S z (j+k)) Δ := by
  refine ⟨M*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 7 n)] with k hk b _ hb a ha
  obtain ⟨c, hcb, hb⟩ := hb
  have hv := h _ (show 0 < ((2:ℝ)^(j+k))⁻¹ by positivity) k ((le_max_right _ _).trans hk)
  filter_upwards [hc,small_radius hS hr hs (j+k),hb,hv] with i hi hu hb he
  have hb' : z i * (L i).cost G H (r i) (((2:ℝ)^(j+k))⁻¹*S i) ≤ b :=
    (hb.trans hcb).le
  have ht := hi.high hM hK G hH hu.1 hu.2 ((le_max_left _ _).trans hk) (hz i).le he hb'
  have hh : 2^k * (((2:ℝ)^(j+k))⁻¹*S i) = 1 * (((2:ℝ)^j)⁻¹*S i) := by
    rw [pow_add]
    field_simp
  rw [hh] at ht
  exact ht.trans ha.le

theorem back_bounded (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) (j : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (back L G H r S z j) :=
  isBoundedUnder_of_eventually_le ((hb j _ (lt_add_one _)).mono fun _ hi => hi.le)

theorem doubled_bounded (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C)
    (hH : H.Inside) (hS : Tendsto S atTop atTop)
    (hr : ∀ i, 1 ≤ r i) (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hz : ∀ i, 0 < z i)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    IsBoundedUnder (· ≤ ·) atTop (doubled L G H r S z) := by
  refine bounded ?_ hC (back_bounded hb 0)
  filter_upwards [hc, small_radius hS hr hs 0] with i hi hu
  simp only [pow_zero, inv_one, one_mul] at hu
  have hv : S i ≤ 2*S i :=
    le_mul_of_one_le_left ((zero_le_one.trans hu.1).trans hu.2) one_le_two
  simp only [doubled, back, pow_zero, inv_one, one_mul, mul_left_comm C (z i)]
  exact mul_le_mul_of_nonneg_left (hi.free hC G hH hu.1 hu.2 hv) (hz i).le

theorem Rate.exchange (h : Rate L S Δ K n) (hK : 1 ≤ K) (hΔ : 0 ≤ Δ)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C) (hM : 0 < M)
    (hH : H.Inside) (hS : Tendsto S atTop atTop)
    (hr : ∀ i, 1 ≤ r i) (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hz : ∀ i, 0 < z i)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    Exchange Δ (doubled L G H r S z) (back L G H r S z) (full L G H r S z) := by
  refine ⟨doubled_bounded hc hC hH hS hr hs hz hb, M*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 7 n)] with j hj
  have hu := h.bound hK hc hC hM G hH (show 0 < ((2:ℝ)^j)⁻¹ by positivity)
    (show max 7 n ≤ j+1 by omega) (small_radius hS hr hs j) (fun i => (hz i).le)
    (back_bounded hb j)
  have he (i) : 2^(j+1) * (((2:ℝ)^j)⁻¹*S i) = 2*S i := by
    rw [pow_succ]
    field_simp
  simp only [he] at hu
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_))
  · exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by linarith)
  · refine le_limsup_of_le (back_bounded hb j) ?_
    intro a ha
    obtain ⟨i, hi⟩ := ha.exists
    exact (mul_nonneg (hz i).le ((L i).cost_nonneg ..)).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
