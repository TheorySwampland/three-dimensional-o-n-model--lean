module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg.Move

/-! # The total variation of the product kernel controls removal of smoothing -/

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

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

theorem mass (m : ℕ) (hs : ∑ v ∈ windowBox n h, kernel n h v = 1) :
    ∑ v ∈ grid m n h, weights n h v = 1 := by
  unfold weights
  rw [grid,← Finset.prod_univ_sum (fun _ : Fin m => windowBox n h)
    (fun _ v => kernel n h v)]
  simp only [hs,Finset.prod_const_one]

theorem variation (m : ℕ) (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K) :
    ∑ v ∈ grid m n h, |weights n h v| ≤ K^m := by
  simp only [weights,Finset.abs_prod]
  rw [grid,← Finset.prod_univ_sum (fun _ : Fin m => windowBox n h)
    (fun _ v => |kernel n h v|),Fin.prod_const]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hk _

theorem average_error (f : (Fin m → Site) → ℝ) (c : ℝ)
    (hs : ∑ v ∈ windowBox n h, kernel n h v = 1)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K) (hE : 0 ≤ E)
    (he : ∀ v ∈ grid m n h, |f v - c| ≤ E) :
    |(∑ v ∈ grid m n h, weights n h v * f v) - c| ≤ K^m * E := by
  have h : (∑ v ∈ grid m n h, weights n h v * f v) - c =
      ∑ v ∈ grid m n h, weights n h v * (f v - c) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass m hs,one_mul]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (variation m hk) hE))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he v hv) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
