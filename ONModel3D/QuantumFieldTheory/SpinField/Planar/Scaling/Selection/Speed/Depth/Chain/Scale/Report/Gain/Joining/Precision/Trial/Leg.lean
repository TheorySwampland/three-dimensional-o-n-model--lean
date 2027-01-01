module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Fields

/-! Retain the actual compensated table and its physical
one-leg replacement, before any finite exterior is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Letter.Period.Magnetic
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
open Initial
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {f : Setup v r}
    {a : StationaryCoordinates v.K f.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates f.dynamics.Q) v.q f.dynamics.F}
    (W : Short.Free.Fields a (Δ+2*σ))
    (s : Spectrum Q Δ) {b : Mark.Book κ} {l n k B : ℕ} {q : ℝ}

include W hd ht in
theorem measured_legs (he : X.F.ends = b.ends)
    (hi : Mark.Orbit.Invariant b ℝ) (hl : 0 < l)
    (hn : X.F.ratio.val^l = (width m:ℝ)^n) (hk : 0 < k) :
    Initial.Place.Invariant X.F (Network.Flow.value X.F.cost X.F.period_pos X.o η.width) ∧
      Initial.Place.Substitute X.h X.o (X.replacement h s k) := by
  have hs := W.similarity 0 _ (W.ordinary 0)
  have hp := X.printed hd he (W.physical 0) hs
  have hr := W.replaces (X.lower ht) X.c (X.window s hd h ht) X.valid X.m.control.dual'
    (X.ordinary_sheet hd) he hi hl hn hk
  exact ⟨X.invariant hd hs hp,X.substitute hd h ht s k hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
