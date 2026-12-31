module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Fields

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
theorem physical (g : Initial.Layout X.F u q) (hB : 1 < B)
    (hodd : _root_.Odd B) (hb : X.F.ratio.val = B) (ha : Admissible X.F η Δ)
    (hf : Full (normalizedKernel Q) Δ) (he : X.F.ends = b.ends)
    (hi : Mark.Orbit.Invariant b ℝ) (hl : 0 < l)
    (hn : X.F.ratio.val^l = (width m:ℝ)^n) (hk : 0 < k) :
    Nonempty (Reading.Sheet η (X.replacement h s k) g s.system B) := by
  have hr := W.replaces (X.lower ht) X.c (X.window s hd h ht) X.valid X.m.control.dual'
    (X.ordinary_sheet hd) he hi hl hn hk
  exact X.sheet hd h ht s k g hB hodd hb ha hf he (W.physical 0)
    (W.similarity 0 _ (W.ordinary 0)) hi (W.keeps 0 _) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
