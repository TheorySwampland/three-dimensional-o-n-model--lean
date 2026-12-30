module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Correction.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Total

/-! Integrate all translated exterior window products before averaging over stress sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position)
open Selection.Network.Eliminate.Origin.Cap.Traction (Room Steady side roots side_bounds position_norm smooth_bound)
open Equator.Trace.Source.Local.Report.External (Region Supported)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open Selection.Network.Eliminate.Origin.Cap.Law (Spread)

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential} {r D : ℝ}
open Stress.Fixed (Observable)
open Selection.Network.Eliminate.Origin.Cap.Traction (places weigh word word_sum weight_bound)
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing continuous_probe linearArray)
open Response.Root (Scale)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ} {d : Design}

theorem pairing_sum {X : Observable} (hX : Continuous X) (b : Length.Band) (a : Site)
    {ι : Type*} (s : Finset ι) (C : ι → ℝ) {Y : ι → Observable} (hY : ∀ i ∈ s, Continuous (Y i)) :
    pairing (XY.freeState b) X a (fun σ => ∑ i ∈ s, C i * Y i σ) =
      ∑ i ∈ s, C i * pairing (XY.freeState b) X a (Y i) := by
  let ν := (XY.freeState b).toMeasure
  change (∫ σ, move a X σ * (∑ i ∈ s, C i * Y i σ) ∂ν) =
    ∑ i ∈ s, C i * ∫ σ, move a X σ * Y i σ ∂ν
  have hi (i) (hi : i ∈ s) : Integrable (fun σ => move a X σ * (C i * Y i σ)) ν :=
    ((continuous_move hX a).mul ((hY i hi).const_mul _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

theorem linear_word (hS : IsRawField S) {n : ℕ} {h : ℝ} (s : Scale n d.A h)
    (b : Length.Band) (z : Spacing) (R : Finset Site) (P : Potential)
    (l : Fin m → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    linear d b n h P R (word S (fun _ => z) h (mesh n) hf l) =
    ∑ x ∈ places (mesh n) hf, weigh (mesh n) f x *
      linear d b n h P R (probe (fun _ => z) n h l x) := by
  have he : word S (fun _ => z) h (mesh n) hf l = fun σ => ∑ x ∈ places (mesh n) hf,
      weigh (mesh n) f x * probe (fun _ => z) n h l x σ :=
    funext fun σ => (word_sum hf hS h l σ).symm
  rw [he]
  simp only [linear,Finset.mul_sum]
  rw [Finset.sum_comm (s := places (mesh n) hf)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairing_sum (linear_continuous d s b P a) b a _ _ (fun _ _ => continuous_probe ..),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
