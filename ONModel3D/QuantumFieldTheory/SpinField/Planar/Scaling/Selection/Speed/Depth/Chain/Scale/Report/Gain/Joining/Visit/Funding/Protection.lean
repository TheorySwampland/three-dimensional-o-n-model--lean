module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Display
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use two levels of protection. The larger one contains both guards of the first frame at the exact common period. -/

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

def innerProtection (L : ℝ) (w : ℕ) := 32 * (L * ((3^w:ℕ):ℝ))
def protection (L : ℝ) (w : ℕ) := L * 4096 * ((3^w:ℕ):ℝ)^2

theorem inner_le (hL : 4096 ≤ L) (w : ℕ) : L ≤ innerProtection L w := by
  have hw : 1 ≤ ((3^w:ℕ):ℝ) := Nat.one_le_cast.mpr (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)))
  unfold innerProtection
  linarith only [hL,mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ L)]

theorem protection_le (hL : 4096 ≤ L) (w : ℕ) : innerProtection L w ≤ protection L w := by
  have hw : 1 ≤ ((3^w:ℕ):ℝ) := Nat.one_le_cast.mpr (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)))
  have hp := le_self_pow₀ hw (by decide : 2 ≠ (0:ℕ))
  have hl : 0 < L := by linarith only [hL]
  unfold innerProtection protection
  linarith only [mul_le_mul_of_nonneg_left hp hl.le,
    mul_pos hl (zero_lt_one.trans_le hw)]

variable (B : Display hν S p₀ sp y M w L (protection L w) C₀)

theorem Display.room_bound :
    2 * (16 * (B.t.frame.protect * B.t.frame.period)) = innerProtection L w := by
  rw [B.t.protect,B.t.period,innerProtection]
  ring

theorem Display.guards (hL : 4096 ≤ L) :
    2 * (16 * (innerProtection L w * B.t.frame.period)) ≤ protection L w := by
  rw [B.t.period,innerProtection,protection]
  have h : 0 < L := by linarith
  linarith only [mul_nonneg h.le (sq_nonneg ((3^w:ℕ):ℝ))]

theorem Display.protected (hL : 4096 ≤ L) :
    B.X.F.protect ≤ protection L w := by
  rw [B.protect]
  exact (inner_le hL w).trans (protection_le hL w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
