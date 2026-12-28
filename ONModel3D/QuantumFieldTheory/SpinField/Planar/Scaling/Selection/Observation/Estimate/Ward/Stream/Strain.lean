module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Field

/-! # The symmetric strain contracted with the physical lattice tensor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology

variable {F : Difference.Tensor}

open Discrete (moment moment_sum moment_smul tensor Window Raw)
open Construction.Displacement (step_mem negative_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
    {l : Fin n → Fin 2} {B : ℝ} {W : Window n}

theorem moment_contraction (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (l : Fin n → Fin 2)
    (x : Fin n → Site) (A : Stress.Tensor) (y : Site) :
    moment ν l x (fun ω => contraction A (U ω)) y =
      ∑ i, ∑ j, A i j * correlation ν U l x i j y := by
  let g (i j : Fin 3) : Observable := A i j • (fun ω => U ω i j)
  have he : (fun ω => contraction A (U ω)) = ∑ i, ∑ j, g i j := by
    funext ω
    simp only [contraction,Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul]
  have hi (i j) : Integrable (g i j) ν.toMeasure :=
    ((hU.state i j).1.integrable (by norm_num)).const_mul _
  have hj (i) : Integrable (∑ j, g i j) ν.toMeasure :=
    integrable_finsetSum' _ fun j _ => hi i j
  rw [he,moment_sum l x hν hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment_sum l x hν (hi i)]
  exact Finset.sum_congr rfl fun j _ => moment_smul l x ν (A i j) (fun ω => U ω i j) y

theorem symm_sum (D Y : Stress.Tensor) (hY : Y.IsSymm) :
    (∑ i, ∑ j, (D i j + D j i) / 2 * Y i j) = ∑ j, ∑ i, D i j * Y i j := by
  have he (i j) : (D i j + D j i) / 2 * Y i j =
      D i j * Y i j / 2 + D j i * Y j i / 2 := by
    rw [hY.apply i j]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => D i j * Y i j), add_halves]

theorem moment_strain (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hs : ∀ ω, (U ω).IsSymm)
    (a : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site) (F : Difference.Tensor)
    (hy : y ∈ box M) :
    moment ν l x (fun ω =>
      contraction (Stress.strain (Stokes.velocity (extend a M F)) (point a y)) (U ω)) y =
      ∑ j, ∑ i, diff a i (curl F j) y * correlation ν U l x i j y := by
  let Y : Stress.Tensor := Matrix.of fun i j => correlation ν U l x i j y
  have hY : Y.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    change moment ν l x (fun ω => U ω j i) y = moment ν l x (fun ω => U ω i j) y
    rw [show (fun ω => U ω j i) = (fun ω => U ω i j) from
      funext fun ω => (hs ω).apply i j]
  rw [moment_contraction hν hU]
  simp only [Stress.strain,Matrix.of_apply,differential a F hy]
  exact symm_sum (Matrix.of fun i j => diff a i (curl F j) y) Y hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
