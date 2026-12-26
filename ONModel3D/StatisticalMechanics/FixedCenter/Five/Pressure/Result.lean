module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Estimate
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Increase
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Result

/-! The pressure increment in one easy plane, at the exponent used by the
five-plane recursion. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Filter PhaseDiagram
open Moderate.Pressure (mem_outer planeRatio planeRatio_pos growth growth_le growth_trivial
  volume volume_pos)

variable {N : ℕ+} {β : ℝ} {a b : Fin N}

/-- The excess field cost and the integrated anisotropy cost are both of order
`s ^ (567/467)` in the homogeneous isotropic torus. -/
theorem bound (hN : 10 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) : Five.PressureBound β a b := by
  obtain ⟨c, -, hca, hcb⟩ := Large.Window.exists_axis (by omega : 4 ≤ N.val) a b a
  obtain ⟨C, c₀, u₁, hC, hc₀, hu₁, -, hb⟩ := exists_scale (by omega) hβ hz hab hca hcb
  have hc := mem_outer.mpr ⟨hca, hcb⟩
  have hκ := planeRatio_pos N
  let G := 1 + c₀ * C + 1 / (planeRatio N * u₁ ^ Q)
  let q := (1 / (planeRatio N * c₀)) ^ r
  refine ⟨G * q, by positivity, fun s hs hs1 => ?_⟩
  let t := s / planeRatio N
  have ht : 0 < t := by positivity
  have hts : t * planeRatio N = s := div_mul_cancel₀ _ hκ.ne'
  let u := (t / c₀) ^ (Q - 4)⁻¹
  have hu : 0 < u := by positivity
  have hu4 : c₀ * u ^ (Q - 4) = t := by
    have : u ^ (Q - 4) = t / c₀ := Real.rpow_inv_rpow (by positivity) (by norm_num [Q])
    rw [this, mul_div_cancel₀ _ hc₀.ne']
  have huQ : u ^ Q = q * s ^ r := by
    have h1 : t / c₀ = 1 / (planeRatio N * c₀) * s := by
      simp only [t]
      field_simp
    rw [← Real.rpow_mul (by positivity), show (Q - 4)⁻¹ * Q = r by rw [r_eq, div_eq_inv_mul],
      h1, Real.mul_rpow (by positivity) hs.le]
  have hfin (k : ℕ) (h : growth β a b k s ≤ volume k * (G * u ^ Q)) :
      growth β a b k s ≤ G * q * s ^ r * Fintype.card (DyadicTorus k) := by
    refine h.trans_eq ?_
    rw [huQ, volume]
    ring
  change ∀ᶠ k in atTop, growth β a b k s ≤ G * q * s ^ r * Fintype.card (DyadicTorus k)
  by_cases huu : u ≤ u₁
  · filter_upwards [hb u hu huu] with k hk
    obtain ⟨h, hh, hl, hD⟩ := hk
    rw [hu4] at hD
    refine hfin k ?_
    have h1 := growth_le hβ.le hab hc ht.le hh.le (by positivity : 0 ≤ C * u ^ 4) hD
    rw [hts] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (volume_pos k).le)
    have h2 : t * (C * u ^ 4) = c₀ * C * u ^ Q := by
      have h4 : u ^ (Q - 4) * u ^ 4 = u ^ Q := by simpa using split_power hu 4
      rw [← hu4, ← h4]
      ring
    have h3 : 0 ≤ 1 / (planeRatio N * u₁ ^ Q) * u ^ Q := by positivity
    simp only [G]
    linarith
  · refine .of_forall fun k => hfin k ?_
    have h1 := growth_trivial (β := β) (k := k) hβ.le hab hc ht.le
    rw [hts] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (volume_pos k).le)
    have h2 : u₁ ^ Q ≤ u ^ Q := Real.rpow_le_rpow hu₁.le (not_le.mp huu).le (by norm_num [Q])
    have h3 : t ≤ 1 / (planeRatio N * u₁ ^ Q) * u ^ Q := by
      calc
        t ≤ 1 / planeRatio N := div_le_div_of_nonneg_right hs1 hκ.le
        _ = 1 / (planeRatio N * u₁ ^ Q) * u₁ ^ Q := by field_simp
        _ ≤ _ := by gcongr
    have h4 : 0 ≤ (1 + c₀ * C) * u ^ Q := by positivity
    simp only [G]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
