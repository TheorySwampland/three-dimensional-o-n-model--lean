module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Disk
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

/-! Real analyticity survives normalization of a nonzero magnetic wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

omit [CompleteSpace H] in
theorem norm {Z : ℝ → H} (h : AnalyticAt ℝ Z θ) (hp : 0 < ‖Z θ‖) :
    AnalyticAt ℝ (fun u => ‖Z u‖) θ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hs : AnalyticAt ℝ (fun u => ‖Z u‖^2) θ := by
    have he : (fun u => ‖Z u‖^2) = fun u => ⟪Z u,Z u⟫_ℝ :=
      funext fun u => (real_inner_self_eq_norm_sq _).symm
    rw [he]
    exact ((innerSL ℝ).analyticAt_bilinear _).comp (h.prod h)
  have hy := ((hs.log (sq_pos_of_pos hp)).mul (analyticAt_const (v := (1:ℝ)/2))).rexp
  refine hy.congr ?_
  filter_upwards [h.continuousAt.norm.eventually_const_lt hp] with u hu
  change Real.exp (Real.log (‖Z u‖^2) * (1/2)) = ‖Z u‖
  rw [← Real.rpow_def_of_pos (sq_pos_of_pos hu),← Real.sqrt_eq_rpow,Real.sqrt_sq hu.le]

omit [CompleteSpace H] in
theorem normalize {Z : ℝ → H} (h : AnalyticAt ℝ Z θ) (hp : 0 < ‖Z θ‖) :
    AnalyticAt ℝ (fun u => ((‖Z u‖⁻¹:ℝ):ℂ) • Z u) θ := by
  have hh := ((norm h hp).inv hp.ne').smul h
  exact hh.congr (.of_forall fun u => (Complex.coe_smul _ _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
