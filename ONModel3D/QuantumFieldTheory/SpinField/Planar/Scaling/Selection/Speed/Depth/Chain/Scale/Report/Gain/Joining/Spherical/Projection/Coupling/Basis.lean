module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Template

/-! The averaged front and rear columns give both symmetry laws
on the frozen spectrum, with no independent choice of the internal action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Calibration.High (Supply)
open Mark.Orbit (push)
open Mark (negative)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Critical.Interaction (OrthogonalLaw UnitTwoPoint)
open scoped Classical

variable {κ : Type} [Fintype κ]
    {Q : FieldLaw 2} {Δ p₀ p d u : ℝ} {η : Wide}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {book : Mark.Book κ}
    {c : κ → Label book.lo book.hi →₀ ℝ} {c' : κ → Mobius.Table.Outside →₀ ℝ}
    (hc : book.left = averaged sp.system sp.orthogonal e c)
    (hr : book.right = averaged sp.system sp.orthogonal e c')

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local notation "J" => Grade.law (normalizedKernel Q) Δ

include sp in
theorem reference_sign : Mark.Keeps J negative := by
  have hd : Spherical.Data (normalizedLaw Q) (normalizedKernel Q) Δ :=
    ⟨sp.system.regular.products,sp.system.moments,sp.system.normalized,
      sp.system.geometry.conformal,sp.system.geometry.bounded⟩
  exact Grade.law_keeps hd sp.orthogonal negative

include sp in
theorem reference_similar : Mark.Similar J :=
  Grade.law_similar sp.system.geometry.conformal

include hc hr in
theorem invariant : Mark.Orbit.Invariant book ℝ :=
  Mark.Orbit.invariant sp.system sp.orthogonal e ℝ c' c hc hr

include hc hr in
theorem coherent : Calibration.Symmetry.Cube.Coherent book :=
  ⟨Calibration.Symmetry.Cube.stable (Mark.Group.Band.covariant_front sp e ℝ hc),
   Calibration.Symmetry.Cube.stable (Mark.Group.Band.covariant_rear sp e ℝ hr)⟩

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (he : X.F.ends = book.ends)

include hc hr he

theorem even : Coordinate.Even X :=
  Coordinate.physical_even X he (Grade.law_agrees _ _) (reference_similar sp)
    (invariant sp e hc hr) (reference_sign sp)

theorem low_sign (x : Slot.Mass X.F u) :
    X.m.Q (push negative x) = Coordinate.spin sp p (X.m.Q x) :=
  Coordinate.equivariant X sp he (Grade.law_agrees _ _) (reference_similar sp)
    (invariant sp e hc hr) (reference_sign sp) x

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
