module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Payment

/-! Integrate the one-site readings under the shifted law. The gain in
conditional mean is nonnegative. The first moment of the share and its
conditional mean have the same integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory Real Set
open Split (avg)
open Slope (look mean high)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {f : (V → ℝ) → ℝ}

theorem integrable (hf : Continuous f) : Integrable f G.μ :=
  G.left.integrable G.box hf.continuousOn

theorem integrable_cond (i : V) (hf : Continuous f) :
    Integrable (fun x => look G.d G.P x i f) G.μ :=
  Differential.integrable_look G.box G.left i (G.integrable hf)

theorem integral_cond (i : V) (hf : Continuous f) :
    (∫ x, look G.d G.P x i f ∂G.μ) = ∫ x, f x ∂G.μ :=
  Differential.integral_look G.box G.left i (G.integrable hf)

def H (x : V → ℝ) (i : V) := high G.u G.v G.J G.t G.d x i G.K

def bias (x : V → ℝ) (i : V) := mean G.d G.P x i - mean G.d G.M x i

def excess (x : V → ℝ) (i : V) := x i / G.d i + mean G.d G.P x i - 1

theorem high_nonneg (x : V → ℝ) (hx : x ∈ Icc 0 G.d) (i : V) : 0 ≤ G.H x i :=
  Slope.high_nonneg G.net G.box G.t hx i _

theorem bias_nonneg (x : V → ℝ) (hx : x ∈ Icc 0 G.d) (i : V) : 0 ≤ G.bias x i :=
  sub_nonneg.mpr (Slope.shift_mono G.net G.box G.t hx i)

theorem high_integrable (i : V) : Integrable (fun x => G.H x i) G.μ :=
  G.integrable_cond i (Angular.continuous_tail G.net G.t i G.K)

theorem high_mean (i : V) : (∫ x, G.H x i ∂G.μ) = G.tail i :=
  G.integral_cond i (Angular.continuous_tail G.net G.t i G.K)

theorem bias_cont (i : V) : Continuous (fun x => G.bias x i) :=
  (Slope.plus_mean_cont G.net.strength _ _ _).sub (Slope.base_mean_cont _ _ _ _ _)

theorem excess_cont (i : V) : Continuous (fun x => G.excess x i) :=
  (((continuous_apply i).div_const _).add
    (Slope.plus_mean_cont G.net.strength _ _ _)).sub continuous_const

theorem conditional_mean (i : V) :
    (∫ x, mean G.d G.P x i ∂G.μ) = (∫ x, x i ∂G.μ) / G.d i := by
  have h := G.integral_cond i (continuous_apply i)
  simp only [Slope.look_coordinate, integral_const_mul] at h
  exact (eq_div_iff (G.box.pos i).ne').mpr ((mul_comm _ _).trans h)

theorem delta_eq (i : V) : G.delta i = 2 * (∫ x, x i ∂G.μ) - G.d i := by
  have := G.left.prob G.box
  have hi : Integrable (fun x => x i) G.μ := G.integrable (continuous_apply i)
  change (∫ x, 2 * x i - G.d i ∂G.μ) = _
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

theorem excess_mean (i : V) : (∫ x, G.excess x i ∂G.μ) = G.delta i / G.d i := by
  have := G.left.prob G.box
  have hi : Integrable (fun x => x i / G.d i) G.μ := (G.integrable (continuous_apply i)).div_const _
  have hm : Integrable (fun x => mean G.d G.P x i) G.μ :=
    G.integrable (Slope.plus_mean_cont G.net.strength _ _ _)
  have hj : Integrable (fun x => x i / G.d i + mean G.d G.P x i) G.μ := hi.add hm
  unfold excess
  rw [integral_sub hj (integrable_const _), integral_add hi hm,
    integral_const, probReal_univ, one_smul, integral_div, G.conditional_mean, G.delta_eq]
  have hd := G.box.pos i
  field_simp
  ring

theorem removed_mean (i : V) :
    (∫ x, G.lost x i ∂G.μ) ≤ Slope.ceiling G.D ^ 2 *
      (if G.r ≤ G.d i then G.tail i else G.visits i) / G.d i := by
  have hi := G.integrable_cond i (G.lost_cont i)
  rw [← G.integral_cond i (G.lost_cont i)]
  split
  next h =>
    rw [← G.high_mean i, ← integral_const_mul, ← integral_div]
    refine integral_mono_ae hi (((G.high_integrable i).const_mul _).div_const _) ?_
    filter_upwards [G.left.ae_mem G.box] with x hx
    simp only [lost, kept, ite_eq_left h]
    exact Slope.bad_moment G.net G.box G.t hx i G.hk
  next h =>
    have hv := Angular.continuous_visits G.net G.t i
    change _ ≤ _ * (∫ x, Angular.visits _ _ _ _ x i ∂G.μ) / _
    rw [← G.integral_cond i hv, ← integral_const_mul, ← integral_div]
    refine integral_mono_ae hi (((G.integrable_cond i hv).const_mul _).div_const _) ?_
    filter_upwards [G.left.ae_mem G.box] with x hx
    simp only [lost, kept, ite_eq_right h, sub_zero]
    exact Slope.gain_moment G.net G.box G.t hx i

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
