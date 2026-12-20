module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointGrowth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.WindowKernel

/-! The entire ordered-time family of os/time.md from the real point
words and their spectral cutoffs. The single-letter stage vanishes by
centering. All other stages use the same logarithmic scale coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) {k : ℕ} {t q : ℝ}

open MeasureTheory QFTInfra.Foundation

def singleKernel (r : ℕ) : Vacuum.TimeKernel 0 1 r where
  complex := fun _ _ => 0
  continuous := continuousOn_const
  holomorphic := fun _ => differentiableOn_const _
  bound := by
    intro z _ _
    have hδ : 0 ≤ osiiTimeBoundaryDistance 0 z := Metric.infDist_nonneg
    rw [norm_zero]
    positivity

theorem single_edge (r : ℕ) : TimeEdge (k := 0) 0 (singleKernel r).stage := by
  intro f _ _ _ _
  have he (τ : Fin 0 → ℝ) (χ : SchwartzMap (Section43SpatialSpace 2 0) ℂ) :
      (singleKernel r).stage.distribution (osiiPositiveRealTimeEmbed τ) χ = 0 := by
    have hz : osiiPositiveRealTimeEmbed τ ∈ osiiTimeRightHalfPlane 0 :=
      fun j => Fin.elim0 j
    rw [(singleKernel r).stage_apply hz]
    simp only [singleKernel,zero_mul,integral_zero]
  simp only [he,integral_zero,zero_apply]

def kernels (hd : ChartDensity M K) : PointKernels N 1 (Vacuum.windowRate A.C (coefficient A))
  | 0, _ => singleKernel _
  | _+1, l => Vacuum.of_windows A.one_le_C (coefficient_one A)
      (window A hd l) (window_onChart A hd l)

def family (hd : ChartDensity M K) : TimeFamily N :=
  PointKernels.family (kernels A hd) one_pos

theorem uniform (hd : ChartDensity M K) : (family A hd).Uniform :=
  PointKernels.uniform (kernels A hd) one_pos

theorem edges (hd : ChartDensity M K) (h1 : ∀ l, M 1 l = 0) : (family A hd).Edges M := by
  intro k l
  change TimeEdge (M (k+1) l) (kernels A hd k l).stage
  cases k with
  | zero =>
    change TimeEdge (M 1 l) (singleKernel (Vacuum.windowRate A.C (coefficient A))).stage
    rw [h1 l]
    exact single_edge _
  | succ k =>
    exact Vacuum.of_windows_timeEdge A.one_le_C (coefficient_one A)
      (window A hd l) (window_onChart A hd l) hd h.invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
