module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Variation.Swap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Cancel
import Mathlib.Tactic.Positivity

/-! Each Taylor coefficient of a moving test has derivative equal to
the same coefficient of the variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation

open Filter MvPowerSeries
open Magnetic.Germ (formal)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × ℝ → ℝ} {t : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem shift (d : ι →₀ ℕ) (i : ι) {p q : MvPowerSeries ι ℝ} (h : pderiv i p = q) :
    coeff (d+Finsupp.single i 1) p = ((d i:ℝ)+1)⁻¹ * coeff d q := by
  rw [← h,coeff_pderiv,mul_comm (coeff _ _),inv_mul_cancel_left₀ (by positivity)]

theorem derivative (h : AnalyticAt ℝ f (0,0)) (d : ι →₀ ℕ) :
    HasDerivAt (fun r => coeff d (formal (slice f r))) (coeff d (formal (variation f))) 0 := by
  induction d using Residue.Prepare.mono_induction generalizing f with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,Magnetic.Germ.constant]
    have he : HasFDerivAt (fun r => slice f r 0)
        ((fderiv ℝ f (0,0)).comp (ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ)) 0 :=
      h.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right 0 0)
    exact he.hasDerivAt
  | step d i ih =>
    rw [shift d i (variation_coordinate i h)]
    refine ((ih (analytic (Pi.single i 1,0) h)).const_mul _).congr_of_eventuallyEq ?_
    have ht : Tendsto (fun r : ℝ => ((0:ι → ℝ),r)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h.eventually_analyticAt] with r hr
    exact shift d i (coordinate i hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Variation
end
