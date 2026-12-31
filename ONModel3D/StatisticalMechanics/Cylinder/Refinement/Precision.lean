module

public import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Comparison
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Coarse
import Mathlib.Tactic

/-! The transverse zero mode gives the magnetization estimate with the
original spectral exponent. Only the sum over nonzero modes requires
interpolation with the inverse-square bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)
open scoped Topology

variable {N : ℕ+} {β ρ m δ a : ℝ} {r : ℕ} [NeZero r]

theorem Power.magnetic_error (h : Power N β ρ m r δ a) (hN : 2 ≤ N.val)
    (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ K > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |magnetic N L β ρ m r t - m| ≤ K * upper δ L / (L.val:ℝ)^a := by
  let i : Fin N := ⟨1,hN⟩
  have hi : i ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [i])
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*m*C,by positivity,?_⟩
  filter_upwards [h] with L hL t ht
  have ht' := (Excess.lower_pos δ L).trans_le ht.1
  have he := (hL t ht i 0 (fundamental_zero L r)).1
  rw [scaled_zero L β hρ hm r ht' hi,abs_div,abs_of_pos (mul_pos hm ht'),
    div_le_iff₀ (mul_pos hm ht'),div_mul_eq_mul_div] at he
  exact he.trans (div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left ht.2 (mul_pos hC hm).le])
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem Power.square_bound (h : Power N β ρ m r δ a) (hN : 2 ≤ N.val)
    (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ K : ℝ, ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 4 * |magnetic N L β ρ m r t ^ 2 - m^2| ≤
        K * (upper δ L ^ 5 / (L.val:ℝ)^a) := by
  obtain ⟨C,_,hh⟩ := h.magnetic_error hN hρ hm
  refine ⟨(1 + m)*C,?_⟩
  filter_upwards [hh] with L hL t ht
  have hv := (abs_add_le (magnetic N L β ρ m r t) m).trans
    (add_le_add (magnetic_bound _ _ _ _ _ _ _) (abs_of_pos hm).le)
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hv (hL t ht) (abs_nonneg _)
    (by positivity)) (by positivity)).trans_eq (by ring)

private theorem absorb {q : ℕ} {E : ℕ+ → ℝ → ℝ} {ε : ℝ}
    (hq : δ * q < a) (he : 0 < ε)
    (h : ∃ K : ℝ, ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      E L t ≤ K * (upper δ L ^ q / (L.val:ℝ)^a)) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L), E L t ≤ ε := by
  obtain ⟨K,hK⟩ := h
  have ht : Tendsto (fun L => upper δ L ^ q / (L.val:ℝ)^a) widths (𝓝 0) := by
    refine (((tendsto_rpow_atTop (sub_pos.mpr hq)).comp
      Skew.width_limit).inv_tendsto_atTop).congr fun L => ?_
    change ((L.val:ℝ) ^ (a - δ * q))⁻¹ = _
    rw [Real.rpow_sub (width_pos L),inv_div,Real.rpow_mul_natCast (width_pos L).le,upper]
  have hx := ht.const_mul K
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_le_const he,hK] with L hl hL t hT
  exact (hL t hT).trans hl

theorem Power.approx (h : Power N β ρ m r δ a) (hδ : 0 < δ) (ha : δ < a/16)
    (ha' : a ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 2 * |pairing N L β ρ m r t - d N * curvature r t| ≤ ε :=
  absorb (q := 4) (a := a/4) (by push_cast; linarith) he (h.pairing_bound hδ ha')

theorem Power.precise (h : Power N β ρ m r δ a) (hN : 2 ≤ N.val)
    (hρ : 0 < ρ) (hm : 0 < m) (ha : δ * 5 < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 4 * |magnetic N L β ρ m r t ^ 2 - m^2| ≤ ε :=
  absorb (q := 5) (a := a) (by exact_mod_cast ha) he (h.square_bound hN hρ hm)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
