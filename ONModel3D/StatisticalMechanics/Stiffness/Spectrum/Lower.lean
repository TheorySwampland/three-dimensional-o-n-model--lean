module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Slab

/-! The form of a positive kernel on a long box is at least the transverse
coefficient of its symbol times the volume, up to a small fraction. The box is
wide, and its first side is much longer than the other two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory Set Ward
open scoped Topology

variable {K : Site → ℝ} {F : Momentum → ℂ} {r ε : ℝ}

theorem slab_nonneg (i : Fin 3) (B : Set ℝ) (k : Momentum) : 0 ≤ slab i B k :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem ae_interior : ∀ᵐ k ∂volume.restrict (cube 3), k ∈ interior (cube 3) ∧ k ≠ 0 := by
  have h : (interior (cube 3) : Set (Fin 3 → ℝ)) =ᵐ[volume] cube 3 := by
    rw [interior_cube]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  refine Filter.Eventually.and ?_ (ae_restrict_of_ae (Measure.ae_ne volume 0))
  rw [← Measure.restrict_congr_set h]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- A quadratic form is nonnegative on every finite set of sites. -/
def IsPositive (K : Site → ℝ) : Prop :=
  ∀ (s : Finset Site) (c : Site → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * K (x - y)

theorem IsPositive.symbol_nonneg (h : IsPositive K) (hF : HasSymbol K 0 F) {k : Momentum}
    (hk : k ∈ interior (cube 3)) (h0 : k ≠ 0) : 0 ≤ (F k).re :=
  Ward.symbol_nonneg hF.1 K
    (by simpa only [phase_zero, one_mul] using (reads_of_symbol hF).value) h hk
    (symbol_continuousAt hF hk h0)

/-- The lower bound of the symbol outside the four slabs. -/
theorem symbol_lower (h : IsPositive K) (hF : HasSymbol K 0 F) (hr : 0 < r) (hε : 0 < ε)
    (hεr : ε ≤ r) {δ s : ℝ} (hs : 0 < s) (hsδ : ε / (4 * r) * s ≤ δ)
    (hd : ∀ k : Momentum, k ≠ 0 → (∀ i, |k i| < δ) →
      ‖F k - (r * (1 - k 0 * k 0 / momentumSq k) : ℝ)‖ < ε / 4) :
    ∀ᵐ k ∂volume.restrict (cube 3), r - ε / 2 ≤ (F k).re + (r - ε / 2) *
      (slab 0 (far (ε / (4 * r) * s)) k + slab 1 (near s) k + slab 1 (far δ) k +
        slab 2 (far δ) k) := by
  have ha : 0 < r - ε / 2 := by linarith only [hε, hεr]
  filter_upwards [ae_interior] with k hk
  have h0 := h.symbol_nonneg hF hk.1 hk.2
  have n0 := slab_nonneg 0 (far (ε / (4 * r) * s)) k
  have n1 := slab_nonneg 1 (near s) k
  have n2 := slab_nonneg 1 (far δ) k
  have n3 := slab_nonneg 2 (far δ) k
  have one {i : Fin 3} {B : Set ℝ} (hi : k i ∈ B) : slab i B k = 1 := indicator_of_mem hi _
  by_cases hc : k 0 ∈ far (ε / (4 * r) * s) ∨ k 1 ∈ near s ∨ k 1 ∈ far δ ∨ k 2 ∈ far δ
  · have h1 : 1 ≤ slab 0 (far (ε / (4 * r) * s)) k + slab 1 (near s) k + slab 1 (far δ) k +
        slab 2 (far δ) k := by
      rcases hc with hc | hc | hc | hc <;> rw [one hc] <;> linarith only [n0, n1, n2, n3]
    have := mul_le_mul_of_nonneg_left h1 ha.le
    linarith only [this, h0]
  · simp only [far, near, mem_ofPred_eq, not_or, not_le] at hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    have hm : ∀ i, |k i| < δ := by
      intro i
      fin_cases i
      · exact c0.trans_le hsδ
      · exact c2
      · exact c3
    have hb := (Complex.abs_re_le_norm _).trans_lt (hd k hk.2 hm)
    rw [Complex.sub_re, Complex.ofReal_re] at hb
    have hb' := (abs_lt.mp hb).1
    have hη : 0 < ε / (4 * r) := by positivity
    have hη1 : ε / (4 * r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hεr, hr])
    have hmom : k 1 ^ 2 ≤ momentumSq k := by
      rw [momentumSq, Fin.sum_univ_three]
      nlinarith only [sq_nonneg (k 0), sq_nonneg (k 2)]
    have hk1 : 0 < k 1 ^ 2 := by
      rw [← sq_abs]
      exact pow_pos (hs.trans c1) 2
    have hq : k 0 * k 0 / momentumSq k ≤ ε / (4 * r) := by
      rw [div_le_iff₀ (hk1.trans_le hmom), ← sq, ← sq_abs (k 0)]
      have h2 : |k 0| ^ 2 ≤ (ε / (4 * r) * |k 1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        (c0.le.trans (mul_le_mul_of_nonneg_left c1.le hη.le)) 2
      rw [mul_pow, sq_abs (k 1)] at h2
      refine h2.trans (mul_le_mul ?_ hmom hk1.le hη.le)
      rw [sq]
      exact mul_le_of_le_one_left hη.le hη1
    have hq' := mul_le_mul_of_nonneg_left hq hr.le
    have he : r * (ε / (4 * r)) = ε / 4 := by field_simp
    rw [he] at hq'
    have hz : 0 ≤ (r - ε / 2) * (slab 0 (far (ε / (4 * r) * s)) k + slab 1 (near s) k +
      slab 1 (far δ) k + slab 2 (far δ) k) := mul_nonneg ha.le (by linarith only [n0, n1, n2, n3])
    linarith only [hb', hq', hz]

/-- The form on a wide box which is long in the first direction reads the
transverse coefficient of the symbol. -/
theorem box_lower (h : IsPositive K) (hF : HasSymbol K 0 F)
    (hr : Tendsto (fun k => F k - (r * (1 - k 0 * k 0 / momentumSq k) : ℝ)) (𝓝[≠] 0) (𝓝 0))
    (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∃ L : ℕ, 0 < L ∧ ∀ l T : ℕ, L ≤ l → A * l ≤ T →
      (r - ε) * (T * l ^ 2) ≤
        ∑ x ∈ box (lengths T l), ∑ y ∈ box (lengths T l), K (x - y) := by
  rcases le_or_gt r ε with hc | hc
  · refine ⟨1, one_pos, 1, one_pos, fun l T _ _ => ?_⟩
    have h1 := h (box (lengths T l)) fun _ => 1
    simp only [one_mul] at h1
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity)).trans h1
  have hr0 : 0 < r := hε.trans hc
  have hp := Real.pi_pos
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k : Momentum, k ≠ 0 → (∀ i, |k i| < δ) →
      ‖F k - (r * (1 - k 0 * k 0 / momentumSq k) : ℝ)‖ < ε / 4 := by
    have h1 := Metric.tendsto_nhds.mp hr (ε / 4) (by positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1)
    refine ⟨δ, hδ, fun k hk hm => ?_⟩
    have h3 := h2 (y := k) (by rw [dist_zero_right]; exact (pi_norm_lt_iff hδ).mpr hm) hk
    rwa [dist_zero_right] at h3
  let b := ε / (2 * r)
  let η := ε / (4 * r)
  have hb : 0 < b := by positivity
  have hη : 0 < η := by positivity
  let c := Real.pi * b / 3
  have hc0 : 0 < c := by positivity
  let A := 3 * Real.pi ^ 2 / (η * c * b)
  have hA : 0 < A := by positivity
  refine ⟨A, hA, ⌈max (η * c / δ) (6 * Real.pi ^ 2 / (δ * b))⌉₊ + 1, Nat.succ_pos _,
    fun l T hl hT => ?_⟩
  have hl0 : 0 < l := (Nat.succ_pos _).trans_le hl
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl0
  have hT' : (0:ℝ) < T := (mul_pos hA hl').trans_le hT
  have hmax : max (η * c / δ) (6 * Real.pi ^ 2 / (δ * b)) ≤ l :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hl)
  have hs : 0 < c / l := by positivity
  have hsδ : η * (c / l) ≤ δ := by
    have h1 := (le_max_left _ _).trans hmax
    rw [div_le_iff₀ hδ] at h1
    rw [mul_div_assoc', div_le_iff₀ hl', mul_comm δ]
    exact h1
  have hG : Reads K F := by simpa only [phase_zero, one_mul] using reads_of_symbol hF
  have hm := form_lower hG (Nat.cast_pos.mp hT') hl0 (by linarith only [hε, hc] : 0 ≤ r - ε / 2) (mul_pos hη hs) hs.le hδ
    (symbol_lower h hF hr0 hε hc.le hs hsδ hd)
  refine le_trans ?_ hm
  have e1 : Real.pi ^ 2 / (η * (c / l) * T) ≤ b / 3 := by
    have h1 : 3 * Real.pi ^ 2 / (η * c * b) * l ≤ T := hT
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < η * c * b)] at h1
    rw [div_le_iff₀ (by positivity)]
    have h2 : b / 3 * (η * (c / l) * T) = T * (η * c * b) / (3 * l) := by
      field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    linarith only [h1]
  have e2 : c / l * l / Real.pi = b / 3 := by
    unfold c
    field_simp
  have e3 : 2 * Real.pi ^ 2 / (δ * l) ≤ b / 3 := by
    have h1 := (le_max_right _ _).trans hmax
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  rw [e2, ← mul_assoc (r - ε / 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hf : 1 - b ≤ 1 - Real.pi ^ 2 / (η * (c / l) * T) - b / 3 - 2 * Real.pi ^ 2 / (δ * l) := by
    linarith only [e1, e3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by linarith only [hε, hc] : 0 ≤ r - ε / 2))
  have he : r * b = ε / 2 := by
    unfold b
    field_simp
  nlinarith only [he, mul_pos hε hb]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
