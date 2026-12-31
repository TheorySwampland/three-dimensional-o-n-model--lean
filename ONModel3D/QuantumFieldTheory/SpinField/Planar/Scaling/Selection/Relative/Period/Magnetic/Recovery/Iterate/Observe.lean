module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Germ
import Mathlib.Tactic.Positivity

/-! A scalar test of an analytic observation at one higher order is a
test of its directional derivative on the tangent iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter MvPowerSeries
open Network.Flow (analytic_apply)
open Magnetic.Germ (formal derivative)
open scoped Topology

variable {ι E Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "Z" => (ι → ℝ)

def series (x : (ι → ℝ) → E) (H : (ι → ℝ) × E → Y) (z : ι → ℝ) := H (z,x z)

def slope (i : ι) (H : (ι → ℝ) × E → Y) (p : (ι → ℝ) × E × E) :=
  fderiv ℝ H (p.1,p.2.1) (Pi.single i 1,p.2.2)

def Reads (d : ι →₀ ℕ) (x : (ι → ℝ) → Y) (b : Y) : Prop :=
  ∀ L : Y →L[ℝ] ℝ, coeff d (formal (L ∘ x)) = L b

variable {x : (ι → ℝ) → E} {H : (ι → ℝ) × E → Y}
    {a : E} {b : Y} {d : ι →₀ ℕ}

omit [CompleteSpace E] [CompleteSpace Y] [DecidableEq ι] in
theorem series_analytic (hx : AnalyticAt ℝ x 0) (hh : AnalyticAt ℝ H (0,x 0)) :
    AnalyticAt ℝ (series x H) 0 := hh.comp_of_eq (analyticAt_id.prod hx) rfl

omit [CompleteSpace E] in
theorem slope_analytic (i : ι) (h : AnalyticAt ℝ H (0,a)) (b : E) :
    AnalyticAt ℝ (slope i H) (0,a,b) := by
  have hp : AnalyticAt ℝ (fun p : Z × E × E => (p.1,p.2.1)) (0,a,b) :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hq : AnalyticAt ℝ (fun p : Z × E × E => ((Pi.single i 1 : Z),p.2.2)) (0,a,b) :=
    analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)
  exact analytic_apply (h.fderiv.comp_of_eq hp rfl) hq

theorem Reads.succ (i : ι) (hx : AnalyticAt ℝ x 0) (hh : AnalyticAt ℝ H (0,x 0))
    (h : Reads d (series (lift (Pi.single i 1) x) (slope i H)) b) :
    Reads (d + Finsupp.single i 1) (series x H) (((d i : ℝ)+1)⁻¹ • b) := by
  intro L
  have hu := series_analytic hx hh
  have hv := series_analytic (analytic_lift (Pi.single i 1) hx) (slope_analytic i hh _)
  have ht : Tendsto (fun z => (z,x z)) (𝓝 0) (𝓝 ((0:Z),x 0)) :=
    tendsto_id.prodMk_nhds hx.continuousAt
  have he : pderiv i (formal (L ∘ series x H)) =
      formal (L ∘ series (lift (Pi.single i 1) x) (slope i H)) := by
    refine derivative ((L.analyticAt _).comp hu) ((L.analyticAt _).comp hv) i ?_
    filter_upwards [hx.eventually_analyticAt,ht.eventually hh.eventually_analyticAt]
      with z hz hb
    have hd := hb.differentiableAt.hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk hz.differentiableAt.hasFDerivAt)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd).fderiv.symm _
  have hw := h L
  rw [← he,coeff_pderiv] at hw
  rw [map_smul,smul_eq_mul,← hw,mul_comm (coeff _ _),inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
