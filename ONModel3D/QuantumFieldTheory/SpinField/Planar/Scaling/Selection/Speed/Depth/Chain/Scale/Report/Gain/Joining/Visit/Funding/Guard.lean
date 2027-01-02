module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Protection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve a full extra period for the larger registration guard on the transported table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

def outerProtection (L : ℝ) (w : ℕ) := 8 * ((3^w:ℕ):ℝ) * protection L w

theorem outer_bound (hL : 4096 ≤ L) (w : ℕ) : protection L w ≤ outerProtection L w := by
  have hw : 1 ≤ ((3^w:ℕ):ℝ) := Nat.one_le_cast.mpr (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)))
  have hl : 0 ≤ protection L w :=
    ((by linarith only [hL] : 0 ≤ L).trans (inner_le hL w)).trans (protection_le hL w)
  exact le_mul_of_one_le_left hl (by linarith only [hw])

theorem outer_le (hL : 4096 ≤ L) (w : ℕ) : L ≤ outerProtection L w :=
  (inner_le hL w).trans ((protection_le hL w).trans (outer_bound hL w))

variable (B : Display hν S p₀ sp y M w L (outerProtection L w) C₀)

theorem Display.inner :
    2 * (16 * (B.t.frame.protect * B.t.frame.period)) = innerProtection L w := by
  rw [B.t.protect,B.t.period,innerProtection]
  ring

theorem Display.outer :
    64 * (16 * (innerProtection L w * B.t.frame.period)) * B.t.frame.period =
      outerProtection L w := by
  rw [B.t.period,innerProtection,outerProtection,protection]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
