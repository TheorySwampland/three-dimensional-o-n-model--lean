module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Linear

/-! # Finite magnetic averages of the exact strain reading -/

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

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

def averaged (ν : Mesh.Grid.Law) (U : Discrete.Raw)
    (l : Fin m → Fin 2) (x : Fin m → Site) (n : ℕ) (h : ℝ) (M : ℕ)
    (A : Stokes.Potential) :=
  ∑ v ∈ grid m n h, weights n h v * reading ν (mesh n) U l (x+v) M A

theorem factor_eq (z : Spacing → Spacing) (n : ℕ) (h : ℝ) (v : Fin m → Site) :
    factor z n h v = (z (mesh n)).val ^ m * weights n h v := by
  rw [Stokes.factor,Finset.prod_mul_distrib,Fin.prod_const]
  exact mul_comm _ _

theorem linear (s : Response.Root.Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (z : Spacing → Spacing) (hw : 0 ≤ w) (e : Experiment n r M w u x A)
    (l : Fin m → Fin 2) :
    (mesh n).val^3 * (∑ y ∈ active M r x,
      pairing ν (linearArray ν W H k d A h n y) y (probe z n h l x)) =
      (z (mesh n)).val ^ m * averaged ν
        (Mesh.sample (Mesh.Grid.Net.reading W ν H k) (fun _ => h) d n) l x n h M A := by
  rw [Finset.mul_sum]
  simp only [Stokes.linear_pairing s hν W H hk, factor_eq]
  rw [Finset.sum_comm,averaged,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum,Stream.reading_active hw e.region,mul_assoc]

theorem error_bound (s : Response.Root.Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (z : Spacing → Spacing) (hw : 0 ≤ w) (e : Experiment n r M w u x A)
    (l : Fin m → Fin 2) :
    |(mesh n).val^3 * (∑ y ∈ active M r x,
        pairing ν (full ν W H k n h (Mesh.depth d h) A y) y (probe z n h l x)) -
      (z (mesh n)).val ^ m * averaged ν
        (Mesh.sample (Mesh.Grid.Net.reading W ν H k) (fun _ => h) d n) l x n h M A| ≤
    (mesh n).val^3 * ∑ y ∈ active M r x,
      |pairing ν (full ν W H k n h (Mesh.depth d h) A y) y (probe z n h l x) -
       pairing ν (linearArray ν W H k d A h n y) y (probe z n h l x)| := by
  have hb := pow_nonneg (mesh n).property.le 3
  rw [← linear s hν W H hk z hw e l,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
