module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity

/-! The actual reference polynomial at the supplied positive width.
The same bounded table works for every coordinate and every reading
which agrees on separated, unmarked diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

open Equator.Rigid (normalizedLaw)

variable (sp : Spectrum Q Δ) (hη : 0 < η.val)

def initialTable (sp : Spectrum Q Δ) (hη : 0 < η.val) :
    Table.Map (S → Local X.F u) :=
  (exists_table X s m S sp.positive hη).choose

theorem represents (φ : Mark.Space ℝ →ₗ[ℝ] ℝ) (hφ : Mark.Agrees φ K Δ) :
    Column.Selected.Represents s m S φ (initialTable X s m S sp hη) :=
  (exists_table X s m S sp.positive hη).choose_spec φ hφ

theorem polynomial {t : Column.Kit X.F u Δ η} (c : Column.Selected X t)
    (x : Fin (s.count m) → low Q Δ p) :
    c.initial s m (fun S => initialTable X s m S sp hη) x =
      ((c.instrument s sp.system.normalized).grid m).polynomial (normalizedLaw Q)
        (c.coordinates s m x) :=
  c.polynomial s sp.system.normalized m (Grade.law K Δ) _ (Grade.law_agrees _ _)
    (Mobius.Table.symmetric sp.system.geometry.conformal) (Grade.law_similar sp.system.geometry.conformal)
    (fun S => represents X s m S sp hη _ (Grade.law_agrees _ _))
    sp.system.regular sp.system.moments x

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
