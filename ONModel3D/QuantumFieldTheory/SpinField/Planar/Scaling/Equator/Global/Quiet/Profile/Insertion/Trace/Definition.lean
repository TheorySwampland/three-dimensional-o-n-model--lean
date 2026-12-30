module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut

/-! The axial calibration uses precisely the pair defining the
absolute magnetic unit. Its length is sampled at logarithmic shift
s minus the convolution variable. The two small holes and the
large cutoff are all measured in the common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Observation.Estimate.Single (spin)

variable (F : Frame)

def coefficient (u s : ℝ) := F.count u - (3 - codim F.ν (F.t+s))

theorem correction_eq (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    F.correction u z ω = F.coefficient u (ω (F.position z)) := rfl

def tracePoint (s v : ℝ) : Site := Pi.single 0 (Profile.width (F.t+s-v) : ℤ)

def traceWord (w : Site) : Observable := spin 0 * shift w (spin 0)

def traceTerm (w z : Site) :=
  (∫ σ, (shift z F.A * traceWord w) σ ∂F.ν.toMeasure) /
    (∫ σ, traceWord w σ ∂F.ν.toMeasure)

def traceWeight (L u : ℝ) (w z : Site) :=
  F.clip L z * (1 - cut u (F.position z) - cut u (F.position z - F.position w))

def traceSum (L u : ℝ) (w : Site) :=
  ∑ z ∈ box (F.extent L), F.traceWeight L u w z * F.traceTerm w z

def traceAverage (L u s : ℝ) :=
  (∫ v, bump v * F.traceSum L u (F.tracePoint s v)) / 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
