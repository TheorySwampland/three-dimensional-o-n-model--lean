module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Denominator
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered boundary of the complex power
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open Complex Filter Set MeasureTheory
open scoped ComplexConjugate

variable {x y : Point 2} {Δ c η : ℝ}

def analytic (Δ c : ℝ) (z : ℂ) (x y : Point 2) :=
  (c : ℂ) * denominatorAt z x y ^ ((-Δ : ℝ) : ℂ)

def vertical (Δ c η : ℝ) (x y : Point 2) :=
  if η = 0 then orderedKernel Δ c x y else analytic Δ c (η * I) x y

theorem ae_regular :
    ∀ᵐ p : Point 2 × Point 2, minkowski (p.1-p.2) (p.1-p.2) ≠ 0 := by
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun x =>
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae Band.away)
  have hc : Continuous (fun p : Point 2 × Point 2 => minkowski (p.1-p.2) (p.1-p.2)) := by
    unfold minkowski
    fun_prop
  exact (isClosed_eq hc continuous_const).measurableSet.compl

theorem vertical_argument (x y : Point 2) :
    Continuous (fun θ : ℝ => denominatorAt (θ * I) x y) :=
  (denominator_diff x y).continuous.comp (continuous_ofReal.mul continuous_const)

private theorem logarithm_limit (hx : x ∈ region) (hy : y ∈ region)
    (hm : 0 < minkowski (x-y) (x-y)) :
    Tendsto (fun θ : ℝ => log (denominatorAt (θ * I) x y)) (𝓝[>] 0)
      (𝓝 ((Real.log (minkowski (x-y) (x-y)) : ℂ) +
        (if x 0 < y 0 then -(π * I) else π * I))) := by
  let w := ((-minkowski (x-y) (x-y) : ℝ) : ℂ)
  have ht : Tendsto (fun θ : ℝ => denominatorAt (θ * I) x y) (𝓝[>] 0) (𝓝 w) := by
    simpa only [ofReal_zero, zero_mul, at_zero] using
      (vertical_argument x y).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hr : w.re < 0 := neg_neg_of_pos hm
  have hw : ‖w‖ = minkowski (x-y) (x-y) := by
    unfold w
    rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hm]
  have hs : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.sin θ := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ h
    exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  split
  next h =>
    have hu := tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hr (show w.im = 0 from rfl)
    rw [hw, sub_eq_add_neg] at hu
    refine hu.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    filter_upwards [hs] with θ hθ
    rw [imaginary_im]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (fall_lt_rise hx hy hm h)) hθ
  next h =>
    have hu := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hr (show w.im = 0 from rfl)
    rw [hw] at hu
    refine hu.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    filter_upwards [hs] with θ hθ
    rw [imaginary_im]
    exact (mul_pos (sub_pos.mpr (rise_lt_fall hx hy hm h)) hθ).le

private theorem phase_value (Δ : ℝ) (hm : 0 < minkowski (x-y) (x-y)) :
    Complex.exp ((if x 0 < y 0 then -(π * I) else π * I) * ((-Δ : ℝ) : ℂ)) =
      orderPhase Δ x y := by
  rw [orderPhase, ite_eq_left hm, ofReal_neg]
  by_cases ht : x 0 < y 0
  · rw [ite_eq_left ht, ite_eq_left ht, phaseFactor, ← exp_conj, map_mul, map_mul, map_neg,
      conj_ofReal, conj_ofReal, conj_I]
    congr 1
    ring
  · rw [ite_eq_right ht, ite_eq_right ht, phaseFactor]
    congr 1
    ring

theorem boundary (Δ c : ℝ) (hx : x ∈ region) (hy : y ∈ region)
    (hm : minkowski (x-y) (x-y) ≠ 0) :
    Tendsto (fun θ : ℝ => analytic Δ c (θ * I) x y) (𝓝[>] 0)
      (𝓝 (orderedKernel Δ c x y)) := by
  have ht : Tendsto (fun θ : ℝ => denominatorAt (θ * I) x y) (𝓝[>] 0)
      (𝓝 ((-minkowski (x-y) (x-y) : ℝ) : ℂ)) := by
    simpa only [ofReal_zero, zero_mul, at_zero] using
      ((vertical_argument x y).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rcases hm.lt_or_gt with h | h
  · have hs := ofReal_mem_slitPlane.mpr (neg_pos.mpr h)
    rw [orderedKernel, orderPhase, ite_eq_right (not_lt.mpr h.le), one_mul,
      abs_of_neg h, ofReal_mul, ofReal_cpow (neg_pos.mpr h).le]
    exact tendsto_const_nhds.mul ((continuousAt_cpow_const hs).tendsto.comp ht)
  · have hl := (logarithm_limit hx hy h).mul_const ((-Δ : ℝ) : ℂ)
    have hd := ((Complex.continuous_exp.tendsto _).comp hl).const_mul (c : ℂ)
    rw [add_mul, Complex.exp_add, phase_value Δ h, ← ofReal_mul, ← ofReal_exp,
      ← Real.rpow_def_of_pos h] at hd
    rw [orderedKernel, abs_of_pos h, ofReal_mul, mul_left_comm, mul_comm (orderPhase _ _ _)]
    refine hd.congr' ?_
    filter_upwards [ht.eventually (eventually_ne_nhds
      (ofReal_ne_zero.mpr (neg_ne_zero.mpr h.ne')))] with θ hθ
    rw [analytic, cpow_def_of_ne_zero hθ]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
