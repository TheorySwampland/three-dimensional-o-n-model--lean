module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Estimate
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Result

/-! Convert the finite-volume variance estimate into the pressure exponent
for four planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Filter PhaseDiagram
open Moderate.Pressure (mem_outer planeRatio planeRatio_pos growth growth_trivial volume volume_pos)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}

theorem of_variance (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hv : Variance β a b c) :
    Four.PressureBound β a b := by
  obtain ⟨u₀, hu₀, hframe⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (frames hN hβ hz hab hca hcb hv)
  change 0 < u₀ at hu₀
  have hc := mem_outer.mpr ⟨hca, hcb⟩
  have hκ := planeRatio_pos N
  let G := 2 + 1 / (planeRatio N * u₀ ^ Q)
  let q := (1 / planeRatio N) ^ r
  refine ⟨G * q, by positivity, fun s hs hs1 => ?_⟩
  let t := s / planeRatio N
  have ht : 0 < t := by positivity
  let u := t ^ (Q - 4)⁻¹
  have hu : 0 < u := by positivity
  have hu4 : u ^ (Q - 4) = t := Real.rpow_inv_rpow ht.le (by norm_num [Q])
  have hts : t * planeRatio N = s := div_mul_cancel₀ _ hκ.ne'
  have huQ : u ^ Q = q * s ^ r := by
    rw [← Real.rpow_mul ht.le, show (Q - 4)⁻¹ * Q = r by rw [r_eq, div_eq_inv_mul],
      show t = 1 / planeRatio N * s by rw [one_div, inv_mul_eq_div],
      Real.mul_rpow (by positivity) hs.le]
  have hG : 2 ≤ G := le_add_of_nonneg_right (by positivity)
  have hfin (k : ℕ) (h : growth β a b k s ≤ volume k * (G * u ^ Q)) :
      growth β a b k s ≤ G * q * s ^ r * Fintype.card (DyadicTorus k) := by
    refine h.trans_eq ?_
    rw [huQ, volume]
    ring
  change ∀ᶠ k in atTop, growth β a b k s ≤ G * q * s ^ r * Fintype.card (DyadicTorus k)
  by_cases huu : u ≤ u₀
  · have hf : ∀ᶠ k in atTop, Frame β a b c k u := hframe ⟨hu, huu⟩
    filter_upwards [hf] with k hk
    have h1 := hk.growth_le hN hβ.le hab hc
    rw [hu4, hts] at h1
    exact hfin k (h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hG (by positivity)) (volume_pos _).le))
  · refine .of_forall fun k => hfin k ?_
    have h1 := growth_trivial (β := β) (k := k) hβ.le hab hc ht.le
    rw [hts] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (volume_pos _).le)
    calc
      t ≤ 1 / planeRatio N := div_le_div_of_nonneg_right hs1 hκ.le
      _ = 1 / (planeRatio N * u₀ ^ Q) * u₀ ^ Q := by field_simp
      _ ≤ G * u ^ Q := mul_le_mul (le_add_of_nonneg_left (by norm_num))
        (Real.rpow_le_rpow hu₀.le (not_le.mp huu).le (by norm_num [Q]))
        (by positivity) (by positivity)

theorem of_split (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b)
    (hi : ∀ c : Fin N, c ≠ a → c ≠ b → Upper β a b c)
    (lo : ∀ c : Fin N, c ≠ a → c ≠ b → Lower β a b c) :
    Four.PressureBound β a b := by
  obtain ⟨c, -, hca, hcb⟩ := Large.Window.exists_axis (by omega : 4 ≤ N.val) a b a
  exact of_variance hN hβ hz hab hca hcb (variance_of_split (hi c hca hcb) (lo c hca hcb))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
