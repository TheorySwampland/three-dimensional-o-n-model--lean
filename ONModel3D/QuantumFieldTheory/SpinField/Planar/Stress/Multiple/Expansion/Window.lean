module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint

/-! Smooth representatives at any finite cutoff. For a dimension-three
mode the normalized error is O(h^(p−3)), so cutoffs larger than nine
are allowed in the three-end estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Insertion.Radial (Space state Good state_smooth inner_state vector)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

open Scaling NonGaussian Critical.Interaction QFTInfra.Field.CorrelationFunction
open Fixed.Construction.Visible
open Insertion.Radial (Band UnitRadius flow boundedOrbit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {p d : ℝ}

theorem magnetic_representative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (p : ℝ) (x : Space (magneticExtension K) Δ) :
    ∃ N : ℕ, ∃ a : Fin N → Word, ∃ c : Fin N → ℝ,
      (∑ i, c i • Word.vector (magneticExtension K) Δ (a i)) - x ∈
        (Band (magneticExtension K) Δ p)ᗮ :=
  representative (magneticExtension_conformal hν hS h)
    (Volume.magnetic_finite hν hS h (Endpoint.estimate hν hS h ht) p) x

theorem magnetic_mode (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hp : 0 ≤ p) {v : Space (magneticExtension K) Δ} (hv : Mode (magneticExtension K) Δ d v) :
    ∃ N : ℕ, ∃ a : Fin N → Word, ∃ c : Fin N → ℝ,
      let w := ∑ i, c i • Word.vector (magneticExtension K) Δ (a i)
      w - v ∈ (Band (magneticExtension K) Δ p)ᗮ ∧ ∀ t : ℝ, UnitRadius t →
        ‖t ^ (-d) • flow (magneticExtension K) Δ t w - v‖ ≤ t ^ (p - d) * ‖w - v‖ := by
  obtain ⟨N,a,c,he⟩ := magnetic_representative hν hS h ht p v
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  exact ⟨N,a,c,he, fun _ hs => error hc hb hs hp hv he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
