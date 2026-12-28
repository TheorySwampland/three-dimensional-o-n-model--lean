module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Mass

/-! # Joint cost of the tensor and its physical divergence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)

def bulk (U : Raw) (k : ℕ) : ℝ :=
  (k:ℝ)^3 * ∑ i, ∑ j, prediction (fun σ => U σ i j) k

/-- The physical tensor and its lattice divergence on one wall. -/
def total (U : Raw) (k : ℕ) : ℝ := bulk U k + bill U k

theorem bill_le_total (U : Raw) (k : ℕ) : bill U k ≤ total U k :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => prediction_nonneg ..))

theorem bulk_le_total (U : Raw) (k : ℕ) : bulk U k ≤ total U k :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => prediction_nonneg ..))

variable {U V W : Raw} {k : ℕ} {D E : ℝ}

theorem TensorData.total_le (h : TensorData U)
    (hp : ∀ p, (k:ℝ)^3 * prediction (scalar p U) k ≤ D)
    (hq : ∀ p, (k:ℝ)^4 * prediction (derivative 0 (scalar p U)) k ≤ E) :
    total U k ≤ 9 * D + 9 * E := by
  refine add_le_add ?_ (h.bill_le hq)
  simp only [bulk,Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h.value hp i j).trans_eq ?_
  simp
  ring

theorem total_comm (U V : Raw) (k : ℕ) : total (U - V) k = total (V - U) k := by
  rw [total,total,bill_comm]
  refine congrArg₂ (·+·) (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)) rfl
  let X := fun σ => V σ i j - U σ i j
  have he : (fun σ => (U-V) σ i j) = (-1:ℝ) • X := by
    funext σ
    simp [X]
  rw [he,prediction_smul,abs_neg,abs_one,one_mul]
  rfl

theorem TensorData.total_triangle (hu : TensorData U) (hv : TensorData V) (k : ℕ) :
    total U k ≤ total V k + total (U - V) k := by
  rw [total,total,total,add_add_add_comm]
  refine add_le_add ?_ (hu.triangle hv k)
  rw [bulk,bulk,bulk,← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := prediction_add_le (hv.bounded i j) ((hu.bounded i j).sub (hv.bounded i j)) k
  rw [add_sub_cancel] at he
  exact he

theorem TensorData.total_chain (hu : TensorData U) (hv : TensorData V)
    (hw : TensorData W) (k : ℕ) :
    total (U - W) k ≤ total (U - V) k + total (V - W) k := by
  have he := (hu.sub hw).total_triangle (hu.sub hv) k
  rwa [sub_sub_sub_cancel_left] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
