module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical

/-! The heat response is invariant on every smooth colored block.
Pass first to the record limit, then to point words with common
mollifiers before projecting onto the closed neutral span. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Law (dimension)
open Equator.Rigid (Measured)
open Symmetry (response_invariant neutral_of_spin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}

theorem neutral {x : space Q (dimension f Q)} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hw : Measured ν S f)
    (h : Realizes ν S f u Q) {p : Ultrafilter ℕ} {s : Spacing}
    (ht : ∀ a : Atom, Tendsto (fun i => response ν (u i)
      (observation ν hS f Q (dimension f Q) s a (h.pos i))) (p : Filter ℕ)
        (𝓝 ⟪x,radial (normalizedKernel Q) (dimension f Q) a.val⟫_ℝ)) :
    x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) := by
  have hc := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1.conformal
  refine neutral_of_spin hν hS hf hw h (Symmetry.point hc x ?_)
  intro m g hg
  let a (i : Spin.Color m) : Atom := ⟨⟨m,i,g⟩,interior_of_valid hg⟩
  refine Symmetry.invariant_of_limit (l := (p : Filter ℕ))
    (z := fun k i => response ν (u k)
      (observation ν hS f Q (dimension f Q) s (a i) (h.pos k))) ?_ ?_
  · exact fun k => response_invariant hν hS f Q _ s (h.pos k) g hg
  intro i
  have he := ht (a i)
  rw [radial_eq hc (show (a i).val.valid from hg)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
