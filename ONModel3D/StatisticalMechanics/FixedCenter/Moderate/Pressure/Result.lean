module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Input
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Fixed
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Increase
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Small

/-! The pressure increase of a homogeneous easy plane at zero spontaneous magnetization,
moderate.md, section 6. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Set Filter PhaseDiagram

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}

/-- For every small scale `u` there is a field of cost `u ^ 23` at which the excess stays of
the order `u ^ 4` up to an anisotropy of the order `u ^ 19`. -/
theorem exists_scale (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hV : VarianceBound β a b c)
    (hA : AnisotropyBound (a := a) (b := b) β c) :
    ∃ C c₀ u₁ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < u₁ ∧ u₁ ≤ 1 ∧ ∀ u : ℝ, 0 < u → u ≤ u₁ → ∀ᶠ k in atTop,
      ∃ h, 0 < h ∧ h * level β a b k 0 h ≤ u ^ 23 ∧
        ∀ s ∈ Icc 0 (c₀ * u ^ 19), excess β a b c k s h ≤ C * u ^ 4 := by
  obtain ⟨K, u₀, hK, h0, hu₁, hV⟩ := hV
  obtain ⟨A, hA0, hA⟩ := hA
  obtain ⟨L, hL, hS⟩ := exists_small_field hN hβ hz hab hca hcb
  have E := elementary hβ.le hab hca hcb
  have hc := mem_outer.mpr ⟨hca, hcb⟩
  let n : ℝ := (N : ℕ) ^ 2
  have hn : 0 ≤ n := by positivity
  let C := fieldConstant n K + (4 * A + 3)
  have hF := fieldConstant_nonneg (n := n) (K := K) hn
  have hC : 0 < C := by positivity
  let K' := 2 ^ 20 * K + 2 ^ 23
  let B := 4 * n * (2 + K' * ((C + 1) * Real.exp (n * K') + 1))
  have hB : 0 ≤ B := by positivity
  let c₀ := 1 / (2 ^ 19 + B)
  have hc₀ : 0 < c₀ := by positivity
  have hc1 : (2 ^ 19 + B) * c₀ = 1 := by
    simp only [c₀]
    field_simp
  have hc2 : 2 ^ 19 * c₀ ≤ 1 := by linarith [mul_nonneg hB hc₀.le]
  have hc3 : B * c₀ ≤ 1 := by linarith
  refine ⟨(C + 1) * Real.exp (n * K'), c₀, u₀ ^ 2, by positivity, hc₀, by positivity,
    pow_le_one₀ h0.le hu₁, fun u hu hu₀ => ?_⟩
  have hu1 : u ≤ 1 := hu₀.trans (pow_le_one₀ h0.le hu₁)
  let h₀ := min (u ^ 23 / 2) ((u ^ 2 / L) ^ 125)
  have hh₀ : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hh1 : h₀ ≤ u ^ 23 / 2 := min_le_left _ _
  have hu23 : u ^ 23 ≤ 1 := pow_le_one₀ hu.le hu1
  have hp23 := pow_pos hu 23
  have hh2 : L * h₀ ^ (1/125 : ℝ) ≤ u ^ 2 := by
    have h1 : h₀ ^ (1/125 : ℝ) ≤ u ^ 2 / L := by
      calc
        _ ≤ ((u ^ 2 / L) ^ 125) ^ (1/125 : ℝ) :=
          Real.rpow_le_rpow hh₀.le (min_le_right _ _) (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    calc
      _ ≤ L * (u ^ 2 / L) := by gcongr
      _ = _ := by field_simp
  let l := Real.log (1 / h₀)
  have hl : 0 ≤ l := Real.log_nonneg (by rw [le_div_iff₀ hh₀]; linarith)
  let ε := (u ^ 4 / (n * l + 1)) ^ 2
  have hε : 0 < ε := by positivity
  have hroot : √ε = u ^ 4 / (n * l + 1) := Real.sqrt_sq (by positivity)
  have hnl : 0 ≤ n * l := by positivity
  have hε8 : ε ≤ u ^ 8 := by
    calc
      ε ≤ (u ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity)
        (div_le_self (by positivity) (by linarith)) 2
      _ = _ := by ring
  have hεu : n * √ε * l ≤ u ^ 4 := by
    rw [hroot]
    calc
      _ = u ^ 4 * (n * l / (n * l + 1)) := by ring
      _ ≤ u ^ 4 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
      _ = _ := mul_one _
  filter_upwards [hV h₀ ε hh₀ hε, hA h₀ (u ^ 4) hh₀ (by positivity),
    hS h₀ hh₀ (by linarith)] with k h1 h2 h3
  refine exists_field E hab hc hK.le h1 h0 hu₁ hu hu₀ hε.le hε8 hh₀ (by linarith)
    (h3.trans hh2) hεu (by simp only [C]; linarith) hc2 hc3 fun s hs hm => ?_
  have hs19 : s ≤ u ^ 19 :=
    hs.2.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have h21 : h₀ ≤ u ^ 21 := by
    have : u ^ 23 ≤ u ^ 21 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
    linarith
  have h4 := h2 (u ^ 21) ⟨h21, pow_le_one₀ hu.le hu1⟩ s
    ⟨hs.1, hs19.trans (pow_le_one₀ hu.le hu1)⟩
  have h5 := E.excess_le (k := k) hs.1 (pow_pos hu 21)
  have h6 : level β a b k s (u ^ 21) ^ 2 ≤ u ^ 4 := by
    calc
      _ ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (E.level_nonneg hs.1 (pow_pos hu 21)) hm 2
      _ = _ := by ring
  have h7 : s ^ (1/3 : ℝ) ≤ u ^ 4 := by
    calc
      _ ≤ (u ^ 12) ^ (1/3 : ℝ) := Real.rpow_le_rpow hs.1
        (hs19.trans (pow_le_pow_of_le_one hu.le hu1 (by norm_num))) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
  have h8 : (u ^ 21) ^ 2 ≤ u ^ 4 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  have h9 : A * (s ^ (1/3 : ℝ) + (u ^ 21) ^ 2) ≤ A * (u ^ 4 + u ^ 4) := by gcongr
  have h10 : 0 ≤ fieldConstant n K * u ^ 4 := by positivity
  simp only [C]
  linarith

/-- The pressure increase of a homogeneous easy plane in the isotropic torus. -/
theorem pressureBound (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hV : VarianceBound β a b c)
    (hA : AnisotropyBound (a := a) (b := b) β c) : PressureBound β a b := by
  obtain ⟨C, c₀, u₁, hC, hc₀, hu₁, hu1, hb⟩ := exists_scale hN hβ hz hab hca hcb hV hA
  have hc := mem_outer.mpr ⟨hca, hcb⟩
  have hκ := planeRatio_pos N
  let G := 1 + c₀ * C + 1 / (planeRatio N * u₁ ^ 23)
  let q := (1 / (planeRatio N * c₀)) ^ (23/19 : ℝ)
  refine ⟨G * q, by positivity, fun s hs hs1 => ?_⟩
  let r := s / planeRatio N
  have hr : 0 < r := by positivity
  have hrs : r * planeRatio N = s := div_mul_cancel₀ _ hκ.ne'
  let u := (r / c₀) ^ (1/19 : ℝ)
  have hu : 0 < u := by positivity
  have hu19 : c₀ * u ^ 19 = r := by
    have : u ^ 19 = r / c₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [this]
    field_simp
  have hu23 : u ^ 23 = q * s ^ (23/19 : ℝ) := by
    have h1 : r / c₀ = 1 / (planeRatio N * c₀) * s := by
      simp only [r]
      field_simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h1,
      Real.mul_rpow (by positivity) hs.le]
    norm_num [q]
  have hfin (k : ℕ) (h : growth β a b k s ≤ volume k * (G * u ^ 23)) :
      growth β a b k s ≤ G * q * s ^ (23/19 : ℝ) * Fintype.card (DyadicTorus k) := by
    refine h.trans_eq ?_
    rw [hu23, volume]
    ring
  change ∀ᶠ k in atTop, growth β a b k s ≤ G * q * s ^ (23/19 : ℝ) * Fintype.card (DyadicTorus k)
  by_cases huu : u ≤ u₁
  · filter_upwards [hb u hu huu] with k hk
    obtain ⟨h, hh, hl, hD⟩ := hk
    rw [hu19] at hD
    refine hfin k ?_
    have h1 := growth_le hβ.le hab hc hr.le hh.le (by positivity : 0 ≤ C * u ^ 4) hD
    rw [hrs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (volume_pos k).le)
    have h2 : r * (C * u ^ 4) = c₀ * C * u ^ 23 := by
      rw [← hu19]
      ring
    have h3 : 0 ≤ 1 / (planeRatio N * u₁ ^ 23) * u ^ 23 := by positivity
    simp only [G]
    linarith
  · refine .of_forall fun k => hfin k ?_
    have h1 := growth_trivial (β := β) (k := k) hβ.le hab hc hr.le
    rw [hrs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (volume_pos k).le)
    have h2 : u₁ ^ 23 ≤ u ^ 23 := pow_le_pow_left₀ hu₁.le (not_le.mp huu).le 23
    have h3 : r ≤ 1 / (planeRatio N * u₁ ^ 23) * u ^ 23 := by
      calc
        r ≤ 1 / planeRatio N := div_le_div_of_nonneg_right hs1 hκ.le
        _ = 1 / (planeRatio N * u₁ ^ 23) * u₁ ^ 23 := by field_simp
        _ ≤ _ := by gcongr
    have h4 : 0 ≤ (1 + c₀ * C) * u ^ 23 := by positivity
    simp only [G]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
