module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strip lower bound for the modular form of a standard real
subspace. The diameter remainder is the removable second-order
quotient of the lower square norm, or any continuous majorant for it.
The upper norm is read in the compact coordinate 1/(1+exp t). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Strip Projection.Axis
open scoped Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : ClosedSubmodule ℝ E} {X : ℂ → E} {V : E} {R G : ℝ → ℝ} {b : ℝ}

/-- The two integrated boundary defects, including the derivative
term, for a bounded analytic trial that need not be a modular orbit. -/
theorem lower (he : Endpoint A (X 0)) (h : Bounded X) (hx : ∀ t : ℝ, X t ∈ A)
    (hd : HasDerivAt (fun t : ℝ => X t) V 0)
    (hm : Matched (‖X 0‖ ^ 2) b R G)
    (hl : ∀ t : ℝ, ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + b * base t + base t ^ 2 * R (base t))
    (hu : ∀ t : ℝ, ‖X (t + π * I)‖ ^ 2 ≤ G (ratio t)) :
    (⟪X 0, V⟫_ℂ).im + (‖X 0‖ ^ 2 - cost R G) / (2 * π) ≤ form A (X 0) := by
  have hπ : 0 < 2 * π := by positivity
  rw [← le_sub_iff_add_le', div_le_iff₀ hπ]
  by_contra! ht
  let ε := (‖X 0‖ ^ 2 - cost R G - (form A (X 0) - (⟪X 0, V⟫_ℂ).im) * (2 * π)) / 24
  have he' : 0 < ε := div_pos (sub_pos.mpr ht) (by norm_num)
  obtain ⟨p, k, hp, hk, hi⟩ := hm.approximate he'
  obtain ⟨q, hq⟩ := represents k
  have hb := comparison he h hx hd (majorant_bounded (‖X 0‖ ^ 2) b p q)
    (majorant_deriv _ _ _ _) (majorant_zero _ _ _ _) (by
      intro t
      rw [majorant_base]
      exact (hl t).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hp _ (base_mem t)) (sq_nonneg _)))) (by
      intro t
      rw [majorant_rim _ _ _ hq]
      exact (hu t).trans (hk _ (Set.Ioo_subset_Icc_self (ratio_mem t))))
  have hL : (((b : ℂ) + I * (q.coeff 1 : ℂ)) * (1 / 4)).im = q.coeff 1 / 4 := by
    simp
    ring
  rw [hL] at hb
  rw [hq.integral] at hi
  have hc := mul_le_mul_of_nonneg_right hb hπ.le
  unfold ε at hi
  linarith only [hi, hc, ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
