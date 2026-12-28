module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vertical continuity and domination by the real-time kernel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open Complex Filter Set UniqueCFT.Modular
open scoped ComplexConjugate

variable {x y : Point 2} {Δ c η : ℝ} {z : ℂ}

theorem vertical_zero (Δ c : ℝ) (x y : Point 2) : vertical Δ c 0 x y = orderedKernel Δ c x y :=
  ite_eq_left rfl

theorem vertical_top (Δ c : ℝ) (hx : x ∈ region) (hy : y ∈ region) :
    vertical Δ c π x y = (topKernel Δ c x y : ℂ) := by
  rw [vertical, ite_eq_right Real.pi_ne_zero, analytic, at_top,
    ← ofReal_cpow (opening_pos hx hy).le, topKernel, abs_of_pos (opening_pos hx hy), ofReal_mul]

theorem vertical_continuous (Δ c : ℝ) (hx : x ∈ region) (hy : y ∈ region)
    (hm : minkowski (x-y) (x-y) ≠ 0) :
    ContinuousOn (fun θ => vertical Δ c θ x y) (Icc 0 π) := by
  intro θ hθ
  rcases hθ.1.eq_or_lt with h | h
  · subst θ
    have hc : ContinuousWithinAt (fun t => vertical Δ c t x y) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, vertical_zero]
      refine (boundary Δ c hx hy hm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_right (show t ≠ 0 from ne_of_gt ht)).symm
    apply hc.insert.mono
    intro t ht
    exact ht.1.eq_or_lt.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
  · apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun t : ℝ => analytic Δ c (t * I) x y) θ :=
      continuousAt_const.mul ((continuousAt_cpow_const (slit_vertical hx hy h hθ.2)).comp
        (f := fun t : ℝ => denominatorAt (t * I) x y) (vertical_argument x y).continuousAt)
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds h.ne'] with t ht
    exact (ite_eq_right ht).symm

theorem order_norm (Δ : ℝ) (x y : Point 2) : ‖orderPhase Δ x y‖ = 1 := by
  rw [orderPhase]
  split_ifs <;> simp [phase_norm]

theorem ordered_norm (Δ c : ℝ) (x y : Point 2) :
    ‖orderedKernel Δ c x y‖ = |c| * |minkowski (x-y) (x-y)| ^ (-Δ) := by
  rw [orderedKernel, norm_mul, order_norm, one_mul, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

theorem vertical_bound (hd : 0 ≤ Δ) (c η : ℝ) (hx : x ∈ region) (hy : y ∈ region)
    (hm : minkowski (x-y) (x-y) ≠ 0) :
    ‖vertical Δ c η x y‖ ≤ ‖orderedKernel Δ c x y‖ := by
  rw [vertical]
  split
  · exact le_rfl
  · rw [analytic, norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_real, ordered_norm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hm) (vertical_lower hx hy η) (neg_nonpos.mpr hd))
      (abs_nonneg c)

theorem analytic_diff (Δ c : ℝ) (hx : x ∈ region) (hy : y ∈ region) :
    DifferentiableOn ℂ (fun w => analytic Δ c w x y) Borchers.interior :=
  fun z hz => ((differentiableAt_const (c : ℂ)).mul
    (((denominator_diff x y) z).cpow_const (slit hx hy hz))).differentiableWithinAt

theorem analytic_continuous (Δ c : ℝ)
    (hz : z ∈ Borchers.interior) (hx : x ∈ region) (hy : y ∈ region) :
    ContinuousAt (fun p : ℂ × Point 2 × Point 2 => analytic Δ c p.1 p.2.1 p.2.2) (z,x,y) := by
  have h := denominator_continuous.continuousAt (x := (z,x,y))
  exact (continuousAt_const (y := (c : ℂ))).mul
    (h.cpow (continuousAt_const (y := ((-Δ : ℝ) : ℂ))) (slit hx hy hz))

theorem center_value (Δ c : ℝ) (x : Point 2) (hy : y ∈ region) (hz : z.im ≠ 0) :
    (flowFactor (-z.re) y ^ Δ : ℝ) * vertical Δ c z.im x (flowPoint (-z.re) y) =
      analytic Δ c z x y := by
  have hp := factor_pos (-z.re) hy
  have hn := Real.rpow_pos_of_pos hp Δ
  rw [vertical, ite_eq_right hz, analytic, recenter z x hy,
    mul_comm (flowFactor (-z.re) y : ℂ), Complex.mul_ofReal_cpow _ hp.le,
    ← ofReal_cpow hp.le, Real.rpow_neg hp.le, ofReal_inv, analytic]
  field_simp [ofReal_ne_zero.mpr hn.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
