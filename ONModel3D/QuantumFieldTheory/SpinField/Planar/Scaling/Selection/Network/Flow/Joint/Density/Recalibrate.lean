module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Model

/-! Use the point readings as normalizing rows in the ordinary and high calibrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Critical
open Stress.Fusion.Odd
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {κ τ : Type} [Fintype κ]
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixed)
open Eliminate (low)
open Mobius.Table (Kit)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] {r : ℕ}
    {s : Spectrum Q Δ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}

section
variable [FiniteDimensional ℝ (low Q Δ 44)] {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis τ ℝ (sector s.system s.orthogonal 44)}

def calibrated (a : Calibration s e u y F N k f g D) : Calibration s e u y F N k f g D :=
  ⟨normal g,a.vacuum,reset_valid a.valid,a.control,a.bound,
    reset s a.valid a.control a.solution,resetData s a.valid a.control a.solution a.data,
    a.fold,a.spread,a.column⟩

end

variable {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)] {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis τ ℝ (sector s.system s.orthogonal P)}

def graded (a : Grade.Model s e u y F N k f g D) : Grade.Model s e u y F N k f g D :=
  ⟨normal g,a.vacuum,reset_valid a.valid,a.control,a.bound,
    reset s a.valid a.control a.solution,resetData s a.valid a.control a.solution a.data,
    a.fold,a.spread,a.column⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
