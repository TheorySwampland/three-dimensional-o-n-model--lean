module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Tensor

/-! # Subadditivity at one free prediction wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh
open Displacement renaming central → derivative
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sub shift_add shift_zero)

/-- Price of the actual divergence, in units of one integer wall. -/
def bill (U : Raw) (k : ℕ) : ℝ :=
  (k : ℝ)^4 * ∑ j, prediction (divergence U j) k

variable {U V W : Raw} {k : ℕ} {D : ℝ}

theorem TensorData.bill_le (h : TensorData U)
    (hp : ∀ p, (k:ℝ)^4 * prediction (derivative 0 (scalar p U)) k ≤ D) :
    bill U k ≤ 9 * D := by
  rw [bill, Finset.mul_sum]
  have he (j) : (k:ℝ)^4 * prediction (divergence U j) k ≤ 3 * D := by
    refine (mul_le_mul_of_nonneg_left (prediction_finsetSum_le k _
      (fun i => central_bounded (h.bounded i j) i) Finset.univ) (by positivity : 0 ≤ (k:ℝ)^4)).trans ?_
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h.entry hp i j
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans_eq ?_
  simp
  ring

theorem TensorData.divergence_bounded (h : TensorData U) (j : Fin 3) :
    IsBoundedObservable (divergence U j) :=
  IsBoundedObservable.finsetSum _ (fun i => central_bounded (h.bounded i j) i) _

theorem divergence_sub (U V : Raw) (j : Fin 3) :
    divergence (U - V) j = divergence U j - divergence V j := by
  rw [divergence,divergence,divergence,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    central_sub i (fun σ => U σ i j) (fun σ => V σ i j)

theorem bill_comm (U V : Raw) (k : ℕ) : bill (U - V) k = bill (V - U) k := by
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [divergence_sub,divergence_sub,← neg_sub,← neg_one_smul ℝ,prediction_smul,
    abs_neg,abs_one,one_mul]

theorem TensorData.triangle (hu : TensorData U) (hv : TensorData V) (k : ℕ) :
    bill U k ≤ bill V k + bill (U - V) k := by
  rw [bill,bill,bill,← mul_add,← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  have he := prediction_add_le (hv.divergence_bounded j) ((hu.sub hv).divergence_bounded j) k
  rwa [divergence_sub, add_sub_cancel, ← divergence_sub] at he

theorem TensorData.chain (hu : TensorData U) (hv : TensorData V)
    (hw : TensorData W) (k : ℕ) :
    bill (U - W) k ≤ bill (U - V) k + bill (V - W) k := by
  have he := (hu.sub hw).triangle (hu.sub hv) k
  rwa [sub_sub_sub_cancel_left] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
