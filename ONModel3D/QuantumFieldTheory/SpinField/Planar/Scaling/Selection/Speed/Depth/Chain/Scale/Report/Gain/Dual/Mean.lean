module

public import UniqueCFT.Lattice.Report.Bayes
public import Mathlib.Analysis.MeanInequalitiesPow

/-! The posterior and the round trip through a channel contract finite moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset UniqueCFT.Report

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

theorem mean_rpow (q : Law Ω) (f : Ω → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |q.mean f| ^ r ≤ q.mean (fun x => |f x| ^ r) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (q.abs_mean_le f) (zero_le_one.trans hr)).trans ?_
  exact Real.rpow_arith_mean_le_arith_mean_rpow univ q.mass (fun x => |f x|)
    (fun x _ => (q.positive x).le) q.total (fun x _ => abs_nonneg _) hr

theorem post_rpow (q : Law Ω) (K : Ω → Law Γ) (f : Ω → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    (q.bind K).mean (fun y => |(q.posterior K y).mean f| ^ r) ≤
      q.mean (fun x => |f x| ^ r) := by
  calc
    _ ≤ (q.bind K).mean (fun y => (q.posterior K y).mean (fun x => |f x| ^ r)) :=
      (q.bind K).mean_mono fun y => mean_rpow (q.posterior K y) f hr
    _ = _ := q.posterior_average K _

theorem pre_rpow (q : Law Ω) (K : Ω → Law Γ) (f : Ω → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    q.mean (fun x => |(K x).mean (fun y => (q.posterior K y).mean f)| ^ r) ≤
      q.mean (fun x => |f x| ^ r) := by
  calc
    _ ≤ q.mean (fun x => (K x).mean (fun y => |(q.posterior K y).mean f| ^ r)) :=
      q.mean_mono fun x => mean_rpow (K x) _ hr
    _ = (q.bind K).mean (fun y => |(q.posterior K y).mean f| ^ r) := (q.bind_mean K _).symm
    _ ≤ _ := post_rpow q K f hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
