module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The radial contraction is symmetric, strictly positive and invariant
under the modular conjugation of the disk. An eigenvector at one radius
is an eigenvector at every radius, with the corresponding power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Conjugation E}
    {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E}

namespace Heats

private theorem ratio_nonneg {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : 0 ≤ (1 - r) / (1 + r) :=
  div_nonneg (by linarith [hr.2]) (by linarith [hr.1])

variable (h : Heats J l p)
include h

/-- The two triangular orders of the contraction coincide. -/
theorem radial_swap {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : E) :
    p ((1 - r) / (1 + r)) (l (-log ((1 + r) ^ 2 / (4 * r)))
      (J.push (p ((1 - r) / (1 + r))) x)) = radial J l p r x := by
  have h₀ := ratio_nonneg hr
  have hr₀ := hr.1
  have hq : 0 < (1 + r) ^ 2 / (4 * r) := by positivity
  have hz : 1 + (1 - r) / (1 + r) * ((1 + r) ^ 2 / (4 * r) * ((1 - r) / (1 + r))) =
      (1 + r) ^ 2 / (4 * r) := by
    field_simp
    ring
  rw [h.down _ h₀, neg_neg, Real.exp_log hq, h.exchange _ _ h₀ (by positivity), hz,
    dilate_add, add_neg_cancel, l.zero, h.down _ (by positivity), Real.exp_neg, Real.exp_log hq,
    inv_mul_cancel_left₀ hq.ne']
  rfl

theorem push_symmetric {b : ℝ} (hb : 0 ≤ b) (x y : E) :
    ⟪x, J.push (p b) y⟫_ℂ = ⟪J.push (p b) x, y⟫_ℂ := by
  rw [J.push_apply, J.push_apply]
  conv_lhs => rw [← J.twice x, J.inner_eq]
  conv_rhs => rw [← J.twice y, J.inner_eq]
  exact (h.symmetric b hb _ _).symm

theorem radial_symmetric {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x y : E) :
    ⟪x, radial J l p r y⟫_ℂ = ⟪radial J l p r x, y⟫_ℂ := by
  have h₀ := ratio_nonneg hr
  have hl (t : ℝ) (u v : E) : ⟪u, l t v⟫_ℂ = ⟪l (-t) u, v⟫_ℂ := by
    rw [← (l t).inner_map_map (l (-t) u), dilate_add, add_neg_cancel, l.zero]
    rfl
  rw [← h.radial_swap hr x, radial_apply, h.push_symmetric h₀, hl, h.symmetric _ h₀]

theorem radial_contract {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : E) :
    ‖radial J l p r x‖ ≤ ‖x‖ := by
  have h₀ := ratio_nonneg hr
  rw [radial_apply, J.push_apply, J.act.norm_map]
  refine (h.contract _ h₀ _).trans ?_
  rw [J.act.norm_map, (l _).norm_map]
  exact h.contract _ h₀ x

theorem radial_mirror {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : E) :
    J.act (radial J l p r x) = radial J l p r (J.act x) := by
  have hj (s : ℝ) (y : E) : J.act (l s y) = l (-s) (J.act y) := by
    rw [← h.flip, J.twice]
  rw [← h.radial_swap hr (J.act x), radial_apply, J.push_apply, J.push_apply, J.twice, J.twice, hj]

/-- Heat has no kernel. -/
theorem heat_injective {a : ℝ} (ha : 0 ≤ a) {x : E} (hx : p a x = 0) : x = 0 := by
  have hn (n : ℕ) : p (a / 2 ^ n) x = 0 := by
    induction n with
    | zero => rwa [pow_zero, div_one]
    | succ n hi =>
      have hp : 0 ≤ a / 2 ^ (n + 1) := by positivity
      have he := h.symmetric _ hp (p (a / 2 ^ (n + 1)) x) x
      rw [← inner_self_eq_zero (𝕜 := ℂ), he, ← h.add _ _ hp hp,
        show a / 2 ^ (n + 1) + a / 2 ^ (n + 1) = a / 2 ^ n by rw [pow_succ]; field_simp; ring, hi,
        inner_zero_left]
  rcases ha.eq_or_lt with rfl | ha
  · rwa [h.zero] at hx
  have ht : Tendsto (fun n : ℕ => a / 2 ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => show 0 < _ by positivity⟩
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul a
  exact tendsto_nhds_unique ((h.strong x).comp ht)
    (tendsto_const_nhds.congr fun n => (hn n).symm)

theorem radial_injective {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {x : E} (hx : radial J l p r x = 0) :
    x = 0 := by
  have h₀ := ratio_nonneg hr
  rw [radial_apply, J.push_apply] at hx
  have h₁ := h.heat_injective h₀ (J.act.map_eq_zero_iff.mp hx)
  exact h.heat_injective h₀ ((l _).map_eq_zero_iff.mp (J.act.map_eq_zero_iff.mp h₁))

theorem radial_square {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : E) :
    ⟪x, radial J l p r x⟫_ℂ = (‖radial J l p (Real.sqrt r) x‖ : ℂ) ^ 2 := by
  have hs : Real.sqrt r ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hr.1, Real.sqrt_le_one.mpr hr.2⟩
  have he := h.radial_mul hs hs x
  rw [Real.mul_self_sqrt hr.1.le] at he
  rw [← he, h.radial_symmetric hs, inner_self_eq_norm_sq_to_K]
  rfl

theorem radial_positive {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {x : E} (hx : x ≠ 0) :
    0 < (⟪x, radial J l p r x⟫_ℂ).re := by
  have hs : Real.sqrt r ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hr.1, Real.sqrt_le_one.mpr hr.2⟩
  rw [h.radial_square hr, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr fun he => hx (h.radial_injective hs he)) 2

end Heats

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
