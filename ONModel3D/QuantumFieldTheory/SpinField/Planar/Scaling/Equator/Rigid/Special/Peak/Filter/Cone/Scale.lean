module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Start
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation covariance differentiated as an identity of forms.
A vector and its image need not lie in the same generator domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable {A : ℝ → H →L[ℂ] H} {u v : H} {k : ℝ} {f : ℝ → ℝ}

theorem stretch_pair (t : ℝ) (x y : H) :
    ⟪shrink l t y,x⟫_ℂ = ⟪y,stretch l t x⟫_ℂ := by
  change ⟪l (-log (1+t)) y,x⟫_ℂ = ⟪y,l (log (1+t)) x⟫_ℂ
  rw [← (l (log (1+t))).inner_map_map (l (-log (1+t)) y) x, Heats.dilate_add,
    add_neg_cancel, l.zero]
  rfl

theorem scale_pair (h : Branch A) (hx : x ∈ domain A) (hy : y ∈ domain A)
    (ha : 0 < a) (hc : ∀ s > (0:ℝ), stretch l t (A s x) = A (a*s) (stretch l t x)) :
    ⟪shrink l t y,generator A x⟫_ℂ = a • ⟪generator A y,stretch l t x⟫_ℂ := by
  have h₁ := (rate_generator hx).inner_right (shrink l t y)
  have h₂ := ((rate_generator hy).rescale ha).inner_left (stretch l t x)
  rw [inner_neg_right] at h₁
  rw [inner_smul_left_eq_smul,inner_neg_left,smul_neg] at h₂
  apply neg_injective
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [stretch_pair,ContinuousLinearMap.map_smul_of_tower,map_sub,hc _ hs,
    inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_sub_left,inner_sub_right,
    h.symmetric _ (mul_pos ha hs)]

theorem scale_form (h : Branch A) (hx : x ∈ domain A) (hy : y ∈ domain A)
    (hr : Rate (stretch l) x u) (hl : Rate (shrink l) y (-v))
    (h₀ : f 0 = 1) (hf : HasDerivAt f k 0) (hp : ∀ t > (0:ℝ), 0 < f t)
    (hc : ∀ t > (0:ℝ), ∀ s > (0:ℝ), stretch l t (A s x) = A (f t*s) (stretch l t x)) :
    ⟪v,generator A x⟫_ℂ + ⟪generator A y,u⟫_ℂ = -(k • ⟪generator A y,x⟫_ℂ) := by
  have h₁ := hl.inner_left (generator A x)
  rw [inner_neg_left] at h₁
  have h₂ := hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h₀] at h₂
  have h₃ : Tendsto (fun t : ℝ => t⁻¹*(f t-1)) (𝓝[>] 0) (𝓝 k) := by
    simpa only [zero_add,h₀,smul_eq_mul] using hf.tendsto_slope_zero_right
  have h₄ := (h₂.smul (hr.inner_right (generator A y))).add
    (h₃.smul_const ⟪generator A y,x⟫_ℂ)
  rw [one_smul] at h₄
  have he : -⟪v,generator A x⟫_ℂ =
      ⟪generator A y,u⟫_ℂ + k • ⟪generator A y,x⟫_ℂ := by
    refine tendsto_nhds_unique h₁ (h₄.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_sub_left,inner_sub_right,
      scale_pair h hx hy (hp t ht) (hc t ht),h.pair hy hx]
    module
  rw [← neg_eq_iff_eq_neg, neg_add, he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
