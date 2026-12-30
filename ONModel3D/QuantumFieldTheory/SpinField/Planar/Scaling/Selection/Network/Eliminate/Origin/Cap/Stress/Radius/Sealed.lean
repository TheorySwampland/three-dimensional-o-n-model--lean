module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Radius.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Sealed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Probe

/-! Extract the cluster law before choosing its physical radius. Dilation
invariance leaves the law unchanged along the same subsequence, so no
uniform radius over the cluster set is needed for the exterior event bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (Measured)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open Selection.Speed.Depth.Pinned (Sealed sealed_of_subsequence)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem sealed_of_variable_middle (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ∃ (R : Spacing) (C : ℝ), 0 ≤ C ∧ Middle ν S p Q R C) :
    Sealed ν := by
  refine sealed_of_subsequence (S := S) (p := p) hν fun r hr => ?_
  have hv : Vanishing (mesh ∘ r) := mesh_vanishing.comp hr
  obtain ⟨φ,Q,hφ,hl,_⟩ := probe_extract hν hS hp hv
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,hv.subseq hφ,hl.1⟩
  obtain ⟨R,C,hC,hm⟩ := h Q hQ
  exact ⟨φ,hφ,R,Q,C,hC,hm,Mobius.Table.dilate_law hν hS hp hw hQ (hv.subseq hφ) hl.1 R⟩

theorem sealed_of_travels (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ∃ L ≥ (0:ℝ), ∃ M ≥ (0:ℝ),
      ∀ᶠ ρ : ℝ in atTop, ∀ R : Spacing, Travels hν S p Q R L M ρ) :
    Sealed ν := by
  refine sealed_of_variable_middle hν hS hp hw fun Q hQ => ?_
  obtain ⟨L,hL,M,hM,hT⟩ := h Q hQ
  obtain ⟨R,_,C,hC,hm⟩ := middle_of_travels hν hS hp hw hQ hL hM hT
  exact ⟨R,C,hC,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
