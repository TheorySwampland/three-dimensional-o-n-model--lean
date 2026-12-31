module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A stationary arc variable and an independent real test variation
commute before any coefficient is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation

open Filter MvPowerSeries
open Network.Flow (analytic_apply)
open Magnetic.Germ (formal)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × ℝ → ℝ} {t : ℝ}

def slice (f : (ι → ℝ) × ℝ → ℝ) (t : ℝ) (z : ι → ℝ) := f (z,t)

def delta (v : (ι → ℝ) × ℝ) (f : (ι → ℝ) × ℝ → ℝ) (p : (ι → ℝ) × ℝ) :=
  fderiv ℝ f p v

def variation (f : (ι → ℝ) × ℝ → ℝ) := slice (delta (0,1) f) 0

omit [DecidableEq ι] in
theorem analytic (v : (ι → ℝ) × ℝ) {p} (h : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (delta v f) p := analytic_apply h.fderiv analyticAt_const

omit [DecidableEq ι] in
theorem analytic_slice (h : AnalyticAt ℝ f (0,t)) :
    AnalyticAt ℝ (slice f t) 0 :=
  h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

omit [DecidableEq ι] in
theorem commute (v w : (ι → ℝ) × ℝ) {p} (h : AnalyticAt ℝ f p) :
    delta v (delta w f) p = delta w (delta v f) p := by
  unfold delta
  rw [fderiv_clm_apply h.fderiv.differentiableAt (by fun_prop),
    fderiv_clm_apply h.fderiv.differentiableAt (by fun_prop)]
  simpa using ((h.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ f p) v w

theorem coordinate (i : ι) (h : AnalyticAt ℝ f (0,t)) :
    pderiv i (formal (slice f t)) =
      formal (slice (delta (Pi.single i 1,0) f) t) := by
  refine Magnetic.Germ.derivative (analytic_slice h) (analytic_slice (analytic _ h)) i ?_
  have ht : Tendsto (fun z : ι → ℝ => (z,t)) (𝓝 0) (𝓝 (0,t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  have hp : HasFDerivAt (slice f t) ((fderiv ℝ f (z,t)).comp
      (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)) z :=
    hz.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
  exact DFunLike.congr_fun hp.fderiv.symm _

theorem variation_coordinate (i : ι) (h : AnalyticAt ℝ f (0,0)) :
    pderiv i (formal (variation f)) =
      formal (variation (delta (Pi.single i 1,0) f)) := by
  rw [variation,coordinate i (analytic _ h)]
  apply Magnetic.Germ.congr
  have ht : Tendsto (fun z : ι → ℝ => (z,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  exact commute _ _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation
end
