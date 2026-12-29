module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Path
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiating logarithmic amplitudes under a uniform polynomial bound -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Filter
open scoped Topology

variable {k : ℕ}

theorem spectral_deriv (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F G : ℝ → ℝ → ℂ)
    (C : ℝ) (_hC : 0 ≤ C) (u : ℝ)
    (h : ∃ r > (0:ℝ), ∀ t, |t-u| < r → Continuous (F t) ∧ Continuous (G t) ∧
      ∀ s, ‖F t s‖ ≤ C/(1+Real.exp s)^k ∧ ‖G t s‖ ≤ C/(1+Real.exp s)^k ∧
        HasDerivAt (fun z => F z s) (G t s) t) :
    HasDerivAt (fun z => spectral q (F z) 0) (spectral q (G u) 0) u := by
  obtain ⟨r,hr,h⟩ := h
  have hb (t : ℝ) (ht : t ∈ Metric.ball u r) := h t (by rwa [← Real.dist_eq])
  have hu : u ∈ Metric.ball u r := Metric.mem_ball_self hr
  let D (v s : ℝ) := slope (fun z => F z s) u v
  have hm : ∀ᶠ v in 𝓝[≠] u, v ∈ Metric.ball u r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds u hr)
  have hd : ∀ᶠ v in 𝓝[≠] u, Continuous (D v) ∧ ∀ s,
      ‖D v s‖ ≤ C/(1+Real.exp s)^k := by
    filter_upwards [hm,self_mem_nhdsWithin] with v hv hvu
    refine ⟨continuous_const.smul ((hb v hv).1.sub (hb u hu).1),fun s => ?_⟩
    unfold D
    rw [slope_def_module,norm_smul,norm_inv,mul_comm,← div_eq_mul_inv,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hvu))]
    exact (convex_ball u r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z => G z s) (fun t ht => ((hb t ht).2.2 s).2.2.hasDerivWithinAt)
      (fun t ht => ((hb t ht).2.2 s).2.1) hu hv
  rw [hasDerivAt_iff_tendsto_slope]
  refine (spectral_tendsto hq hk C hd (hb u hu).2.1
    (fun s => ((hb u hu).2.2 s).2.1) (fun s => ((hb u hu).2.2 s).2.2.tendsto_slope)).congr' ?_
  filter_upwards [hm,hd] with v hv hD
  rw [slope_def_module]
  refine Lp.ext ?_
  have hs := (Lp.coeFn_sub ..).trans
    ((log_apply hq hk (F v) (hb v hv).1 (fun s => ((hb v hv).2.2 s).1) 0).sub
      (log_apply hq hk (F u) (hb u hu).1 (fun s => ((hb u hu).2.2 s).1) 0))
  filter_upwards [log_apply hq hk (D v) hD.1 hD.2 0,
    Lp.coeFn_smul (v-u)⁻¹ (spectral q (F v) 0 - spectral q (F u) 0),hs] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,hz,Pi.sub_apply]
  exact slope_def_module _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
