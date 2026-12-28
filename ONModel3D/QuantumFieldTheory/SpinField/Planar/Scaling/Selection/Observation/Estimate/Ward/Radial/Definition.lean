module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Packet

/-! # Finite weights for the marked translation test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

def wide (n : ℕ) (h : ℝ) := box (⌈8*((n:ℝ)*h)⌉₊ + 1)

def moving (n : ℕ) (h : ℝ) (j : Fin 3) (v : Site) :=
  -((mesh n).val^3 * axisDerivative j (Response.Probe.profile (mesh n) h)
    (Stress.position (mesh n) v))

def central (n : ℕ) (h : ℝ) (j : Fin 3) (v : Site) :=
  (2*(mesh n).val)⁻¹ * (kernel n h (v-axisStep j) - kernel n h (v+axisStep j))

def weights (n : ℕ) (h : ℝ) (v : Fin m → Site) :=
  ∏ i, kernel n h (v i)

def drift (ν : Mesh.Grid.Law) (l : Fin m → Fin 2) (x : Fin m → Site) (n : ℕ) (h : ℝ) :=
  ∑ v ∈ grid m n h, weights n h v *
    ∑ k, ∑ j, (x k j:ℝ) / 2 * Ward.jump ν l (x+v) k j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
