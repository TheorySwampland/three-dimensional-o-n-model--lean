module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Protect
import Mathlib.Tactic.Linarith

/-! The actual inserted table uses the larger guard. Its step and full scale agree with those of the table that determined the price. -/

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

variable {B : Display hν S p₀ sp y M w U U C₀} (a : Pairing B L)

theorem Pairing.period : B.X.F.period = a.t.frame.period :=
  B.ternary.trans a.t.period.symm

theorem Pairing.long : B.X.F.long = a.t.frame.long := B.length.trans a.t.long.symm

theorem Pairing.ratio : B.X.F.ratio.val = a.t.frame.ratio.val := by
  change B.X.F.period ^ B.X.F.long = a.t.frame.period ^ a.t.frame.long
  rw [a.period,a.long]

theorem Pairing.inner_fit (hL : 4096 ≤ L) :
    Fit {a.t.frame with protect := innerProtection L w} := by
  have hu : innerProtection L w ≤ U :=
    (protection_le hL w).trans ((outer_bound hL w).trans_eq a.outer.symm)
  exact a.fit.weaken (hL.trans (inner_le hL w)) hu

theorem Pairing.guard :
    64 * (16 * (innerProtection L w * a.t.frame.period)) * a.t.frame.period =
      B.X.F.protect := a.guards.trans B.protect.symm

theorem large_period {a : ℕ} (ha : 0 < a) (L : ℝ) :
    ∀ᶠ k : ℕ in atTop, 131072 * L ≤ ((3^(a*k):ℕ):ℝ) := by
  have h : 1 < (3:ℝ)^a := one_lt_pow₀ (by norm_num) ha.ne'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (131072*L) h
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  exact hn.le.trans (pow_le_pow_right₀ h.le hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
