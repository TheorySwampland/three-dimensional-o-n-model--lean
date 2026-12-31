module

public import ONModel3D.StatisticalMechanics.Cylinder.Origin.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Integration over the field window costs two powers of its upper
scale. One comes from the derivative and one from the interval length. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

open Filter
open Shape (widths width_pos magnetic)
open Excess (lower upper)

variable {N : ℕ+} {β ρ δ : ℝ} {r : ℕ} [NeZero r]

theorem variation (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < 1)
    (hr : Connected.Riccati N β ρ (spontaneousMagnetization N β) r δ) :
    ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      ∀ u ∈ Set.Icc (lower δ L) (2 * upper δ L),
        |magnetic N L β ρ (spontaneousMagnetization N β) r t -
          magnetic N L β ρ (spontaneousMagnetization N β) r u| ≤
          C * (L.val:ℝ)^(-(1/100) + 2*δ:ℝ) := by
  obtain ⟨K,hK,hk⟩ := slope hN hβ hm hρ hδ hd hr
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hk] with L hL t ht u hu
  have hp := width_pos L
  have hl := Excess.lower_pos δ L
  have hh := Excess.upper_pos δ L
  have h := (convex_Icc (lower δ L) (2 * upper δ L)).norm_image_sub_le_of_norm_deriv_le
    (f := magnetic N L β ρ (spontaneousMagnetization N β) r)
    (C := K * (2 * upper δ L) * (L.val:ℝ)^(-(1/100):ℝ))
    (fun x hx => (hL x hx).1) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hL x hx).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.2 hK.le) (by positivity))) hu ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hu' : |t-u| ≤ 2 * upper δ L :=
    abs_le.mpr ⟨by linarith only [hl,ht.1,hu.2],by linarith only [hl,ht.2,hu.1]⟩
  refine h.trans ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hp,mul_comm (2:ℝ) δ,Real.rpow_mul hp.le,Real.rpow_ofNat,upper]
  ring

theorem movement (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < 1/1000)
    (hr : Connected.Riccati N β ρ (spontaneousMagnetization N β) r δ) :
    ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |magnetic N L β ρ (spontaneousMagnetization N β) r t -
        magnetic N L β ρ (spontaneousMagnetization N β) r (lower δ L)| ≤
        C * (L.val:ℝ)^(-(1/200):ℝ) := by
  obtain ⟨C,hC,h⟩ := variation hN hβ hm hρ hδ (by linarith only [hd]) hr
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL t ht
  refine (hL t ht _ (Set.left_mem_Icc.mpr (ht.1.trans ht.2))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast L.pos) (by linarith only [hd])) hC.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin
