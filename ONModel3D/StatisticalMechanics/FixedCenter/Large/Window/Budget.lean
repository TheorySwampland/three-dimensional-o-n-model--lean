module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! The sum of the error terms for disjoint windows, normalized by the volume,
uniform-phase-diagram/center/enlarge.md, lines 33–60. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

/-- The normalized error of the windows. -/
def error (k : ℕ) (a r h : ℝ) : ℝ :=
  (a * Real.sqrt k * r^2 + a^2) / k + h ^ (126/125 : ℝ) +
    a * h ^ (1/250 : ℝ) / (Real.sqrt k * r) + a^2 / (k * (r^2 * h))

theorem budget {q t K₀ C₀ a r h η s : ℝ} {k : ℕ} (hk : 0 < k) (hq : 0 ≤ q) (hqt : q * k ≤ t)
    (hK₀ : 0 ≤ K₀) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hr : 0 < r) (hh : 0 < h) (hs : 0 ≤ s)
    (hη : 0 ≤ η) :
    q * (16 * (r^2 * (a * Real.sqrt k * K₀)) + 256 * a^2) +
        (C₀ * h ^ (126/125 : ℝ) * t +
          (Real.sqrt (4 * C₀ * q * t) * (a / r) * 1000 * h ^ (1/250 : ℝ) + 4 * s * (q * η)) +
            q * (16 * (a / r)^2) / h) + 3 * s * (q * η) ≤
      t * ((16 * K₀ + 256 + C₀ + 2000 * Real.sqrt C₀) * error k a r h + 7 * s * η) := by
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have ht : 0 ≤ t := (mul_nonneg hq hk0.le).trans hqt
  have hqk : q ≤ t / k := (le_div_iff₀ hk0).mpr hqt
  have hq1 : q ≤ t := hqk.trans (div_le_self ht (by exact_mod_cast hk))
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  let e₁ := (a * Real.sqrt k * r^2 + a^2) / k
  let e₂ := h ^ (126/125 : ℝ)
  let e₃ := a * h ^ (1/250 : ℝ) / (Real.sqrt k * r)
  let e₄ := a^2 / (k * (r^2 * h))
  have h1 : 0 ≤ e₁ := by positivity
  have h2 : 0 ≤ e₂ := by positivity
  have h3 : 0 ≤ e₃ := by positivity
  have h4 : 0 ≤ e₄ := by positivity
  have hc := Real.sqrt_nonneg C₀
  have b1 : q * (16 * (r^2 * (a * Real.sqrt k * K₀)) + 256 * a^2) ≤
      t * ((16 * K₀ + 256) * e₁) := by
    have h5 : 16 * (r^2 * (a * Real.sqrt k * K₀)) + 256 * a^2 ≤
        (16 * K₀ + 256) * (a * Real.sqrt k * r^2 + a^2) := by
      have h6 : 0 ≤ K₀ * a^2 := by positivity
      have h7 : 0 ≤ a * Real.sqrt k * r^2 := by positivity
      linarith only [h6, h7]
    refine (mul_le_mul hqk h5 (by positivity) (by positivity)).trans_eq ?_
    simp only [e₁]
    ring
  have b2 : Real.sqrt (4 * C₀ * q * t) * (a / r) * 1000 * h ^ (1/250 : ℝ) ≤
      t * (2000 * Real.sqrt C₀ * e₃) := by
    have h5 : Real.sqrt (4 * C₀ * q * t) ≤ 2 * Real.sqrt C₀ * (t / Real.sqrt k) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₀, div_pow, Real.sq_sqrt hk0.le]
      calc 4 * C₀ * q * t ≤ 4 * C₀ * (t / k) * t := by gcongr
        _ = _ := by ring
    calc Real.sqrt (4 * C₀ * q * t) * (a / r) * 1000 * h ^ (1/250 : ℝ) ≤
          2 * Real.sqrt C₀ * (t / Real.sqrt k) * (a / r) * 1000 * h ^ (1/250 : ℝ) := by gcongr
      _ = _ := by simp only [e₃]; field_simp; ring
  have b3 : q * (16 * (a / r)^2) / h ≤ t * (16 * e₄) := by
    calc q * (16 * (a / r)^2) / h ≤ t / k * (16 * (a / r)^2) / h := by gcongr
      _ = _ := by simp only [e₄]; field_simp
  have b4 : s * (q * η) ≤ t * (s * η) := by
    calc s * (q * η) ≤ s * (t * η) := by gcongr
      _ = _ := by ring
  have b5 : (16 * K₀ + 256) * e₁ + C₀ * e₂ + 2000 * Real.sqrt C₀ * e₃ + 16 * e₄ ≤
      (16 * K₀ + 256 + C₀ + 2000 * Real.sqrt C₀) * (e₁ + e₂ + e₃ + e₄) := by
    have hh1 : 0 ≤ (C₀ + 2000 * Real.sqrt C₀) * e₁ := by positivity
    have hh2 : 0 ≤ (16 * K₀ + 256 + 2000 * Real.sqrt C₀) * e₂ := by positivity
    have hh3 : 0 ≤ (16 * K₀ + 256 + C₀) * e₃ := by positivity
    have hh4 : 0 ≤ (16 * K₀ + 240 + C₀ + 2000 * Real.sqrt C₀) * e₄ := by positivity
    linarith only [hh1, hh2, hh3, hh4]
  have b6 := mul_le_mul_of_nonneg_left b5 ht
  change _ ≤ t * ((16 * K₀ + 256 + C₀ + 2000 * Real.sqrt C₀) * (e₁ + e₂ + e₃ + e₄) + 7 * s * η)
  have b7 : C₀ * h ^ (126/125 : ℝ) * t = t * (C₀ * e₂) := by simp only [e₂]; ring
  rw [b7]
  linarith only [b1, b2, b3, b4, b6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
