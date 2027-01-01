module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional

/-! Identify the common joint conditional on a fiber with the quotient for its actual finite posterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open UniqueCFT.Report (Law)
open Meet.Taylor (partition response series partition_unit series_coeff)
open scoped Classical

variable {n i j : ℕ} {x y : Pair}
    {Ω : Type} [Fintype Ω] (p : Law Ω)

set_option maxHeartbeats 700000


variable {Y : Type} [Fintype Y] (K : Ω → Law Y)

theorem conditional_eq (H : Ω → Direction) (g : Ω × Y → Direction) (z : Ω × Y) :
    conditional (jointWeight p K) Prod.snd (fun w => Shield.tilt (H w.1)) g z =
      quotient (p.posterior K z.2) H (fun x => g (x,z.2)) := by
  rw [conditional,given_output,given_output,quotient,mean,mean]
  simp only [smul_eq_C_mul]

variable {H : Ω → Direction} (h : ∀ x, constantCoeff (H x) = 0)
include h

theorem conditional_link (f : Ω × Y → ℝ) (z : Ω × Y) (n : ℕ) :
    linked n (conditional (jointWeight p K) Prod.snd
      (fun w => Shield.tilt (H w.1)) (fun w => C (f w)) z,
      fun t => response (p.posterior K z.2) (path n H t) (fun x => f (x,z.2))) := by
  rw [conditional_eq]
  exact response_link _ h (fun x => f (x,z.2)) n

theorem conditional_expansion (f : Ω × Y → ℝ) (z : Ω × Y) (n : ℕ) :
    coeff n (conditional (jointWeight p K) Prod.snd
      (fun w => Shield.tilt (H w.1)) (fun w => C (f w)) z) =
      ∑ i ∈ range (n+1), Update.Power.extract (n^2) n
        (fun t => coeff i (response (p.posterior K z.2) (path n H t) (fun x => f (x,z.2)))) :=
  (conditional_link p K h f z n).coefficient


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
