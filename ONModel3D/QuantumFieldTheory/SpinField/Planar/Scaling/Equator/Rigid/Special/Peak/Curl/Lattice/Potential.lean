module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Curl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Support

/-! Place a single scalar test in the matrix potential. Symmetry of the
measured tensor converts its strain exactly to the two desired columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External (Supported)
open OrderedPhase.Wick (axisDerivative)

variable {g : RealTest} {n : ℕ} {U : Raw}

def potential (g : RealTest) (i j : Fin 3) : Stokes.Potential :=
  fun a b => if a = j ∧ b = i then g else 0

def derivative (n : ℕ) (g : RealTest) (i a : Fin 3) (z : Site) : ℝ :=
  axisDerivative a (axisDerivative i g) (Stress.position (mesh n) z)

theorem supported (hg : ∀ y, 2 ≤ ‖y‖ → g y = 0) (i j : Fin 3) :
    Supported (potential g i j) 2 := by
  intro a b y hy
  unfold potential
  split
  · exact hg y hy
  rfl

theorem controlled (hg : ∀ q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q g y‖ ≤ 1)
    (i j a b : Fin 3) (q : ℕ) (hq : q ≤ 4) (y : Point 2) :
    ‖iteratedFDeriv ℝ q (potential g i j a b) y‖ ≤ 1 := by
  unfold potential
  split
  · exact hg q hq y
  change ‖iteratedFDeriv ℝ q (0 : Point 2 → ℝ) y‖ ≤ 1
  simp

private theorem velocity (g : RealTest) (i j b : Fin 3) :
    Stokes.velocity (potential g i j) b =
      (if b = j then axisDerivative i g else 0) -
      (if b = i then axisDerivative j g else 0) := by
  simp only [Stokes.velocity,map_sub,Finset.sum_sub_distrib,potential]
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : b = j <;> simp [h,apply_ite]
  by_cases h : b = i <;> simp [h,apply_ite]

theorem read_derivative (hU : ∀ σ, (U σ).IsSymm) (n : ℕ) (g : RealTest) (i j : Fin 3) :
    Linear.read n U (column (derivative n g) i j) =
      Linear.read n U (Linear.strain n (potential g i j)) := by
  unfold Linear.read
  refine Finset.sum_congr rfl fun z _ => congrArg (shift z) ?_
  funext σ
  rw [Linear.strain,Response.contraction_strain _ _ (hU σ),contraction]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (· * U σ a b) ?_
  rw [column,Matrix.of_apply,velocity]
  change _ = axisDerivative a _ _
  rw [map_sub]
  split_ifs <;> first | rfl | (simp only [map_zero]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
end
