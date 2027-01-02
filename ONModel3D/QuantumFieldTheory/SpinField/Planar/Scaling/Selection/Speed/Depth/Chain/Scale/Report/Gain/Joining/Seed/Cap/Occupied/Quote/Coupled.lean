module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Period
import Mathlib.Tactic.Linarith

/-! On the original table, choose the intermediate guard secured by its strengthened copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.Parent.Seed.Orbit (Display Bid)
open Critical MeasureTheory NonGaussian
open Spherical.Projection.Registration (Model)
open scoped Classical

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}


open Calibration.Parent.Seed.Orbit (innerProtection outerProtection inner_le protection_le outer_bound)

variable {B : Display hν S p₀ sp y M w U U C₀}
    (a : Calibration.Parent.Seed.Orbit.Pairing B L)

theorem fitted (hL : 4096 ≤ L) :
    a.t.frame.protect ≤ innerProtection L w ∧
      Fit {a.t.frame with protect := innerProtection L w} := by
  exact ⟨by rw [a.t.protect]; exact inner_le hL w,a.inner_fit hL⟩

theorem opposite {m : Model a.t.frame} {p : Demand sp}
    (h : Ready a.t.gain a.t.book Q Δ (p a.t B.d B.u U)
      (innerProtection L w) (a.bid (issue sp p)).width m) :
    64*m.guard*a.t.frame.period = U ∧ 2*m.guard ≤ B.X.F.protect := by
  have he : 64*m.guard*a.t.frame.period = U := by rw [h.guard]; exact a.guards
  refine ⟨he,?_⟩
  refine le_trans ?_ (he.trans B.protect.symm).le
  linarith only [m.guard_pos,mul_le_mul_of_nonneg_left a.t.frame.period_gt.le
    (zero_le_one.trans m.guard_pos)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
