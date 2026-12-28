module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Origin
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Definition
import Mathlib.Tactic

/-! The transverse zero mode already controls the longitudinal drift at the precision needed for the pairing term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real
variable [NeZero r]

theorem fifth_limit (hd : δ < 1/10) :
    Tendsto (fun L => upper δ L ^ 5 / Real.sqrt L.val) widths (𝓝 0) := by
  have h : 0 < 1/2 - δ * 5 := by linarith
  refine (((tendsto_rpow_atTop h).comp Skew.width_limit).inv_tendsto_atTop).congr fun L => ?_
  have hp := width_pos L
  change ((L.val:ℝ) ^ (1/2 - δ * 5))⁻¹ = _
  rw [upper, Real.rpow_sub hp, inv_div, ← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
  norm_num

theorem magnetic_bound (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    |magnetic N L β ρ m r t| ≤ 1 := by
  rw [magnetic, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
    (by rw [probReal_univ,mul_one])
  exact ae_of_all _ fun σ =>
    (PiLp.norm_apply_le _ _).trans (Cylinder.Typical.mean_bound σ)

theorem Peaks.magnetic_error (h : Peaks N β ρ m r δ) (hN : 2 ≤ N.val) (hρ : 0 < ρ)
    (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |magnetic N L β ρ m r t - m| ≤ C * upper δ L / √L.val := by
  let i : Fin N := ⟨1,hN⟩
  have hi : i ≠ 0 := fun he => absurd (congrArg Fin.val he) (by simp [i])
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*m*C,by positivity,?_⟩
  filter_upwards [h] with L hh t ht
  have hp := (Excess.lower_pos δ L).trans_le ht.1
  have he := (hh t ht i 0 (fundamental_zero L r)).1
  rw [scaled_zero L β hρ hm r hp hi, abs_div, abs_of_pos (mul_pos hm hp),
    div_le_iff₀ (mul_pos hm hp)] at he
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left ht.2 (mul_pos hC hm).le]) (Real.sqrt_nonneg _)

theorem Peaks.precise (h : Peaks N β ρ m r δ) (hN : 2 ≤ N.val) (hρ : 0 < ρ)
    (hm : 0 < m) (hd : δ < 1/10) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 4 * |magnetic N L β ρ m r t ^ 2 - m^2| ≤ ε := by
  obtain ⟨C,_,hh⟩ := h.magnetic_error hN hρ hm
  have hx := (fifth_limit hd).const_mul ((1+m)*C)
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_le_const he,hh] with L hu hL t ht
  have hv := (abs_add_le (magnetic N L β ρ m r t) m).trans
    (add_le_add (magnetic_bound _ _ _ _ _ _ _) (abs_of_pos hm).le)
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hv (hL t ht) (abs_nonneg _) (by positivity)) (by positivity)).trans ?_
  exact (le_of_eq (by ring)).trans hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
