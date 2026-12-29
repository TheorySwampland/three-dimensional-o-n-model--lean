module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Coordinate
import UniqueCFT.Analysis.Rigidity.Approx.TaylorEval
import UniqueCFT.Analysis.Rigidity.Approx.RealizeInjective

/-! Arbitrary formal word series can be read on a centered arc by truncating at the requested order. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear

open Filter Module QFTInfra
open Residue UniqueCFT.Rigidity.Approx
open UniqueCFT.Rigidity.Arc (scalar)
open Selection.Path.Series (trim trim_eq trim_series)
open scoped Topology ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem scalar_eq_taylor {f : (ι → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 r) :
    scalar f = MvPowerSeries.map (algebraMap ℝ ℂ) (taylor p) := by
  have h := hp.hasFPowerSeriesAt
  have hconv := conv_of_radius p (hp.r_pos.trans_le hp.r_le)
  apply Conv.eval_injective (conv_taylor h.analyticAt) hconv
  filter_upwards [eval_taylor h.analyticAt, hconv.homogeneous, h.eventually_hasSum] with x h₁ h₂ h₃
  rw [zero_add] at h₃
  simp only [diagonal_level] at h₂
  exact h₁.trans (h₂.unique (Complex.hasSum_ofReal.mpr h₃)).symm

/-- The coefficient of the actual complex word on a centered arc is its
real formal composition coefficient. The word series need not converge. -/
theorem word_coeff (b : Basis ι ℝ X) (p : FormalMultilinearSeries ℝ X ℝ)
    (v : FormalMultilinearSeries ℝ ℝ X) (hv : v 0 = 0) (a : Terminal.Arc ι)
    (ha : IsLocalHom a) (hr : Fixed.Represents a (Fixed.chart b v)) (k : ℕ) :
    PowerSeries.coeff k (a (Fixed.word b p)) = ((p.comp v).coeff k : ℂ) := by
  let q := p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap
  obtain ⟨r, hq⟩ := trim_series q k
  have hs : Same (k + 1) (Fixed.word b p) (scalar (trim q k).sum) := by
    rw [scalar_eq_taylor hq]
    intro d hd
    simp only [Fixed.word, MvPowerSeries.coeff_map, coeff_taylor _ (d := d) rfl,
      trim_eq (Nat.le_of_lt_succ hd), q]
  have hz : Fixed.chart b v 0 = 0 := by
    ext z
    simp [Fixed.chart, hv]
  rw [Fixed.same_arc ha hs (Nat.lt_succ_self k), Fixed.scalar_coeff ha hr hz ⟨r, hq⟩]
  have ht : ((trim q k).comp (Fixed.chart b v)).coeff k = (q.comp (Fixed.chart b v)).coeff k :=
    Restriction.comp_congr (fun _ hi => trim_eq hi) (fun _ _ => rfl)
  rw [ht, Restriction.comp_coeff, Restriction.comp_coeff]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (p c.length)
  funext j
  exact b.equivFunL.symm_apply_apply (v.coeff (c.blocksFun j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear
end
