module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Read

/-! Averaging a physical readout with its adjoint gives a symmetric
contraction with the same value where both readouts agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole physical placement)
open Light.Ultra (operator)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1)

def symm : physical hν hv ht →L[ℂ] physical hν hv ht :=
  (2 : ℂ)⁻¹ • (read hν hv ht hB + read hν hv ht (B := fun n => (B n).adjoint)
    (fun n => (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n)))

include hB in
private theorem adjoint_bound (n : ℕ) : ‖(B n).adjoint‖ ≤ 1 :=
  (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n)

private theorem matrix (x y : physical hν hv ht) :
    ⟪x,symm hν hv ht hB y⟫_ℂ = ⟪placement hν hv ht x,(2:ℂ)⁻¹ •
      (operator V (Transfer.layer B hB) (placement hν hv ht y) +
        operator V (Transfer.layer (fun n => (B n).adjoint) (adjoint_bound hB))
          (placement hν hv ht y))⟫_ℂ := by
  let j := placement hν hv ht
  let A := read hν hv ht hB
  let D := read hν hv ht (B := fun n => (B n).adjoint) (adjoint_bound hB)
  change ⟪j x,(2:ℂ)⁻¹ • (j (A y)+j (D y))⟫_ℂ = _
  rw [inner_smul_right,inner_smul_right,inner_add_right,inner_add_right]
  change _ * (⟪x,A y⟫_ℂ+⟪x,D y⟫_ℂ) = _
  simp only [A,D,read,Light.Plane.read_inner]

theorem symm_norm : ‖symm hν hv ht hB‖ ≤ 1 := by
  let j := placement hν hv ht
  let T := Transfer.layer B hB
  let R := Transfer.layer (fun n => (B n).adjoint) (adjoint_bound hB)
  let A := operator V T
  let D := operator V R
  have hcontract (C : ℕ → Whole ν →L[ℂ] Whole ν) (hC : ∀ n, ‖C n‖ ≤ 1) :
      ‖operator V (Transfer.layer C hC)‖ ≤ 1 :=
    Light.Ultra.norm_operator V zero_le_one
      (Eventually.of_forall fun p => (Light.Plane.transfer_norm (C p.1) p).trans (hC p.1))
  have hA : ‖A‖ ≤ 1 := hcontract B hB
  have hD : ‖D‖ ≤ 1 := hcontract (fun n => (B n).adjoint) (adjoint_bound hB)
  change sInf {c : ℝ | 0 ≤ c ∧ ∀ x : physical hν hv ht, ‖symm hν hv ht hB x‖ ≤ c * ‖x‖} ≤ 1
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨zero_le_one,fun x => ?_⟩
  rw [one_mul]
  let y := symm hν hv ht hB x
  let w := (2:ℂ)⁻¹ • (A (j x)+D (j x))
  have he : ⟪y,y⟫_ℂ = ⟪j y,w⟫_ℂ := matrix hν hv ht hB y x
  have hx₁ := ((A.le_opNorm (j x)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans_eq (j.norm_map x)
  have hx₂ := ((D.le_opNorm (j x)).trans (mul_le_of_le_one_left (norm_nonneg _) hD)).trans_eq (j.norm_map x)
  have hx : ‖w‖ ≤ ‖x‖ := by
    change ‖(2:ℂ)⁻¹ • (A (j x)+D (j x))‖ ≤ ‖x‖
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx₁ hx₂))
      (inv_nonneg.mpr zero_le_two)).trans_eq ?_
    rw [← two_mul,← mul_assoc,inv_mul_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),one_mul]
  have hsq : ‖y‖^2 ≤ ‖y‖ * ‖x‖ := calc
    ‖y‖^2 = RCLike.re ⟪y,y⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    _ ≤ ‖⟪y,y⟫_ℂ‖ := RCLike.re_le_norm _
    _ = ‖⟪j y,w⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖j y‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * ‖x‖ := by rw [j.norm_map]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  change ‖y‖ ≤ ‖x‖
  rcases (norm_nonneg y).eq_or_lt with hy|hy
  · rw [← hy]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using hsq) hy

theorem symm_inner (x y : physical hν hv ht) :
    ⟪x,symm hν hv ht hB y⟫_ℂ = ⟪symm hν hv ht hB x,y⟫_ℂ := by
  let j := placement hν hv ht
  let A := operator V (Transfer.layer B hB)
  let D := operator V (Transfer.layer (fun n => (B n).adjoint) (adjoint_bound hB))
  have hd : D = A.adjoint := Light.Ultra.operator_adjoint V
    (Eventually.of_forall fun p => (Transfer.transfer_adjoint (B p.1) p).symm)
  have hc : starRingEnd ℂ ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by rw [map_inv₀,map_ofNat]
  calc
    _ = ⟪j x,(2:ℂ)⁻¹ • (A (j y)+D (j y))⟫_ℂ := matrix hν hv ht hB x y
    _ = ⟪(2:ℂ)⁻¹ • (A (j x)+D (j x)),j y⟫_ℂ := by
      rw [inner_smul_right,inner_smul_left,inner_add_right,inner_add_left,hd,
        ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,hc,
        add_comm (⟪A (j x),j y⟫_ℂ) (⟪j x,A (j y)⟫_ℂ)]
    _ = starRingEnd ℂ ⟪j y,(2:ℂ)⁻¹ • (A (j x)+D (j x))⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪y,symm hν hv ht hB x⟫_ℂ :=
      congrArg (starRingEnd ℂ) (matrix hν hv ht hB y x).symm
    _ = _ := inner_conj_symm _ _

theorem symm_apply {x y : physical hν hv ht}
    (hx : read hν hv ht hB x = y)
    (hy : read hν hv ht (B := fun n => (B n).adjoint)
      (fun n => (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n)) x = y) :
    symm hν hv ht hB x = y := by
  simp only [symm,smul_apply,add_apply,hx,hy]
  rw [← two_smul ℂ y,smul_smul,inv_mul_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero),one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
