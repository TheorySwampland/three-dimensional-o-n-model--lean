module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity


/-! The two strip derivatives are computed on one compact interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Real
namespace Squeeze

structure Pairing (G H K : Plane → ℂ) (p : Plane) : Prop where
  tangent : HasFDerivAt G (fderiv ℝ G p) p
  left : fderiv ℝ G p (1,0) = H p
  right : fderiv ℝ G p (0,1) = K p

variable {δ L a s : ℝ} {F : Row} {p : Plane}

private theorem crop (h : Box δ L F) (ha : |p.1| < δ)
    {B : ℝ} (hb : exp p.2 * L ≤ B) :
    (∫ x in Icc (-B) B, integrand F p x) = price F p := by
  rw [price_integral]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [mem_Icc,← abs_le,not_le] at hx
  exact h.support ha (hb.trans_lt hx)

theorem Box.tangent (h : Box δ L F) (ha : |p.1| < δ) :
    Pairing (price F) (price (axis F)) (price (flow F)) p := by
  let B := exp (p.2+1)*L
  let K := Icc (-B) B
  let U := {z : Plane | |z.1| < δ ∧ z.2 < p.2+1}
  have hu : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  have hp : p ∈ U := ⟨ha,lt_add_one _⟩
  have hk : IsCompact K := isCompact_Icc
  have hf : ContDiffOn ℝ 1 (integrand F).uncurry (U ×ˢ K) :=
    fun z hz => ((h.regular_integrand (z := z) hz.1.1).of_le (by simp)).contDiffWithinAt
  have hh := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := integrand F)
    (hu.mem_nhds hp) hk (measure_Icc_lt_top.ne) (Subset.refl K) hf
  have he : price F =ᶠ[𝓝 p] fun z => ∫ x in K, integrand F z x := by
    filter_upwards [hu.mem_nhds hp] with z hz
    exact (crop h hz.1
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz.2.le) h.size.le)).symm
  have hd := hh.congr_of_eventuallyEq he
  have hi : IntegrableOn (fun x => fderiv ℝ (fun v => integrand F v x) p) K := by
    have hm := (hf.fderiv_left hu (n := 0)).continuousOn
    exact (hm.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun x => (p,x)) K (U ×ˢ K) from fun _ hx => ⟨hp,hx⟩)).integrableOn_compact hk
  have hl : exp p.2 * L ≤ B :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr hp.2.le) h.size.le
  refine ⟨hd.differentiableAt.hasFDerivAt,?_,?_⟩
  · rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
    exact (setIntegral_congr_fun measurableSet_Icc
      (fun x _ => (h.integrand_dir ha x).1)).trans (crop h.horizontal ha hl)
  · rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
    exact (setIntegral_congr_fun measurableSet_Icc
      (fun x _ => (h.integrand_dir ha x).2)).trans (crop h.dilate ha hl)

end Squeeze

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
