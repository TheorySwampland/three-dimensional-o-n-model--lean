module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Build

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

variable (s : Spectrum Q Δ) (k : ℕ) {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}

theorem printed (he : X.F.ends = b.ends) (hJ : Mark.Agrees J (normalizedKernel Q) Δ)
    (hs : Mark.Similar J) :
    b.Printed J X.m.D.toLinearMap X.F (Network.Flow.value X.F.cost X.F.period_pos
      (X.plain hd) η.width) := by
  rw [X.ordinary_sheet hd η]
  exact Mark.Book.printed_reference X.valid.fit he X.valid.prints X.valid.linear.dual hJ hs

theorem sheet {q : ℝ} {B : ℕ} (g : Initial.Layout X.F u q) (hB : 1 < B)
    (hodd : _root_.Odd B) (hb : X.F.ratio.val = B) (ha : Admissible X.F η Δ)
    (hf : Full (normalizedKernel Q) Δ) (he : X.F.ends = b.ends)
    (hJ : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hk : ∀ a, Mark.Keeps J a)
    (hr : Normal.Replaces (X.lower ht) X.c (X.plain hd) k) :
    Nonempty (Reading.Sheet η (X.replacement h s k) g s.system B) := by
  have hp := X.printed hd he hJ hs
  have hg := hJ.real_dual X.valid X.m.control.dual'
  exact Reading.build X.h X.c s.system g hB hodd hb h.positive s.positive.le ha
    s.orthogonal hf hJ hp (X.unmarked hd) (X.invariant hd hs hp)
    (fun t => X.color hd t hp he hg hs hi hk) (X.substitute hd h ht s k hr) (X.leg s h k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
