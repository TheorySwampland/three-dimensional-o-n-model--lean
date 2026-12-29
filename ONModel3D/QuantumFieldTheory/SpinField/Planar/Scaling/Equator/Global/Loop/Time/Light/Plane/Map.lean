module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sample

/-! # A comparison map into the true finite plane

The two tables use the same inner bits. The remaining labels of the
finite box retain the conditional square-root amplitude of the actual
free-boundary sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

def restrict (ν : ProbabilityMeasure Config) (p : Index) : Whole ν →L[ℂ] Wave.Layer p :=
  align (fun z : Row (selected ν p) => atom ν z) (fun z => sampleAtom p z)

theorem restrict_bound (ν : ProbabilityMeasure Config) (p : Index) :
    ‖restrict ν p‖ ≤ 1 :=
  align_bound (fun _ _ h => atom_orthogonal ν h)
    (fun _ _ h => sampleAtom_orthogonal p (selected_subset ν p) h)

theorem restrict_adjoint (ν : ProbabilityMeasure Config) (p : Index) :
    (restrict ν p).adjoint =
      align (fun z : Row (selected ν p) => sampleAtom p z) (fun z => atom ν z) := by
  rw [restrict,align,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem norm_atom (ν : ProbabilityMeasure Config) {s : Finset Bit} (x : Row s) :
    ‖atom ν x‖ = Real.sqrt (UniqueCFT.Entropy.weight (data ν) x) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),atom_self,RCLike.re_eq_complex_re,Complex.ofReal_re]

theorem norm_sampleAtom (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s) :
    ‖sampleAtom p x‖ = Real.sqrt (UniqueCFT.Entropy.weight (data (sample p.2.1)) x) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),sampleAtom_self p hs,
    RCLike.re_eq_complex_re,Complex.ofReal_re]

theorem cost_norm (ν : ProbabilityMeasure Config) (p : Index) :
    (∑ z : Row (selected ν p), |‖atom ν z‖-‖sampleAtom p z‖|) ≤
      1 / ((depth ν p:ℝ)+1) := by
  simp only [norm_atom,norm_sampleAtom p (selected_subset ν p)]
  exact (depth_spec ν p).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
