module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Unit

/-! # Rotation estimates on the critical lattice before choosing a limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law} {a D q d α : ℝ} {k : ℕ}

theorem control (hν : IsFreeBoundaryState betaChi ν) :
    ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N := by
  obtain ⟨p,C,hp,hp',hC,h⟩ := pair_bound hν
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Rotation.large_eventually p C)
  refine ⟨max 1 T,fun R hr N hn => ?_⟩
  have hR := (le_max_left ..).trans hr
  exact ⟨hν,zero_lt_one.trans_le hR,p,C,hp,hp',hC,
    hT N ((le_max_right ..).trans hn),h R hR⟩

/-- The angular exponent and its associated rotation bound are
intrinsic to the original lattice law. -/
theorem rotation (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ Planes ν α ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) := by
  obtain ⟨α,hα,hα',h⟩ := planes hν
  exact ⟨α,hα,hα',h,control hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
