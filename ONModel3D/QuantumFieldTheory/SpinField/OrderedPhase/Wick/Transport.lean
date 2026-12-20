module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Transport of two test slots by a common real displacement. The
difference quotient is taken in the Schwartz topology before applying
the jointly continuous bilinear pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation LineDeriv
open Critical (RealTest)
open scoped Topology

private theorem tendsto_ray_remainder (w : Point 2) (f : RealTest) :
    Tendsto (fun h : ℝ => h⁻¹ • (f.compSubConstCLM ℝ (h • w) - f - h • (∂_{-w} f)))
      (𝓝 0) (𝓝 0) := by
  by_cases hw : w = 0
  · simp [hw]
  have hh : Tendsto (fun h : ℝ => h • (-w)) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ (-w))
  have ht := ((tendsto_shift_remainder f).comp hh).const_smul ‖w‖
  rw [smul_zero] at ht
  rw [(schwartz_withSeminorms ℝ (Point 2) ℝ).tendsto_nhds] at ht ⊢
  intro i ε hε
  filter_upwards [ht i ε hε] with h hl
  simp only [Function.comp_apply,lineDerivOp_left_smul] at hl
  simp only [sub_zero,map_smul_eq_mul,norm_inv,norm_smul,norm_neg,
    Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (norm_nonneg _)),smul_neg,neg_neg] at hl ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul] using hl

theorem tendsto_shift_quotient (w : Point 2) (f : RealTest) (t : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • (f.compSubConstCLM ℝ ((t+h) • w) -
      f.compSubConstCLM ℝ (t • w))) (𝓝[≠] 0)
      (𝓝 (∂_{-w} (f.compSubConstCLM ℝ (t • w)) : RealTest)) := by
  let u := f.compSubConstCLM ℝ (t • w)
  have h := ((tendsto_ray_remainder w u).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const (∂_{-w} u)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [smul_sub,inv_smul_smul₀ hs,sub_add_cancel]
  simp only [u,SchwartzMap.compSubConstCLM_comp,add_smul]

variable (T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ)

private theorem directions_zero (v : Point 2) (f g : RealTest)
    (hd : ∀ i : Fin 3, T (axisDerivative i f) g + T f (axisDerivative i g) = 0) :
    T (∂_{v} f) g + T f (∂_{v} g) = 0 := by
  have hv : v = ∑ i : Fin 3, v i • (Pi.single i 1 : Point 2) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hv,lineDerivOp_left_sum,lineDerivOp_left_sum,map_sum,map_sum,LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [lineDerivOp_left_smul,lineDerivOp_left_smul,map_smul,map_smul,LinearMap.smul_apply,
    ← smul_add]
  exact smul_eq_zero_of_right _ (hd i)

theorem transport_pair (hT : Continuous (fun p : RealTest × RealTest => T p.1 p.2))
    (w : Point 2) (f g : RealTest)
    (hd : ∀ t : ℝ, ∀ i : Fin 3,
      T (axisDerivative i (f.compSubConstCLM ℝ (t • w))) (g.compSubConstCLM ℝ (t • w)) +
      T (f.compSubConstCLM ℝ (t • w)) (axisDerivative i (g.compSubConstCLM ℝ (t • w))) = 0) :
    ∀ t : ℝ, T (f.compSubConstCLM ℝ (t • w)) (g.compSubConstCLM ℝ (t • w)) = T f g := by
  let F (t : ℝ) := f.compSubConstCLM ℝ (t • w)
  let G (t : ℝ) := g.compSubConstCLM ℝ (t • w)
  have hG : Continuous G := by
    simpa only [Function.comp_def,neg_neg] using
      (continuous_real_shift g).comp
        (show Continuous (fun t : ℝ => -(t • w)) by fun_prop)
  have hz (t : ℝ) : HasDerivAt (fun s => T (F s) (G s)) 0 t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg : Tendsto (fun h => G (t+h)) (𝓝[≠] (0 : ℝ)) (𝓝 (G t)) :=
      ((hG.comp (continuous_const.add continuous_id)).tendsto' 0 (G t)
        (congrArg G (add_zero t))).mono_left nhdsWithin_le_nhds
    have h₁ := (hT.tendsto (∂_{-w} (F t),G t)).comp
      ((tendsto_shift_quotient w f t).prodMk_nhds hg)
    have h₂ := (hT.tendsto (F t,∂_{-w} (G t))).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_shift_quotient w g t))
    have h := h₁.add h₂
    change Tendsto _ _ (𝓝 (T (∂_{-w} (F t)) (G t) + T (F t) (∂_{-w} (G t)))) at h
    rw [directions_zero T (-w) (F t) (G t) (hd t)] at h
    refine h.congr fun s => ?_
    simp only [Function.comp_apply,F,G,map_smul,map_sub,LinearMap.smul_apply,
      LinearMap.sub_apply,← smul_add,sub_add_sub_cancel]
  intro t
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa [F,G] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
