module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Corner.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Insert.Identity
import Mathlib.Tactic.Ring

/-! Squaring the closed triangular amplitude joins the two near faces
within each square and joins both far faces across the two squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner

variable (m : ℕ+) {C : Type}

open _root_.Matrix

variable [Fintype C]
variable (V : C → ℝ) (B E : C → C → ℝ)
    (hV : ∀ z, 0 ≤ V z) (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)

include hE in
theorem pair_faces (x y : Wire m C) :
    (∑ z : Wire m C, (∏ i, E (x i) (z i)) * (∏ i, E (y i) (z i))) =
      ∏ i, B (x i) (y i) := by
  simp only [← Finset.prod_mul_distrib,← Fintype.prod_sum
    (fun i w => E (x i) w * E (y i) w),hE]

def ends (q : Field m C) (z : Wire m C × Wire m C) : ℝ :=
  bulk m V B q * (∏ i, B (q 0 i) (q i 0)) *
    (∏ i, E (q i (deep m)) (z.2 i)) * (∏ i, E (q (deep m) i) (z.1 i))

include hV hE in
theorem kernel (z : Wire m C × Wire m C) :
    insertKernel (blade m V B E) z =
      (Fintype.card (Field m C) : ℝ)⁻¹ * ∑ q, ends m V B E q z := by
  unfold insertKernel
  rw [Finset.sum_comm]
  simp only [← factor m V B E hV, rect_square, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold ends
  rw [← pair_faces m B E hE (q 0) (fun i => q i 0),Finset.mul_sum,Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

include hE in
theorem sew (q r : Field m C) :
    (∑ z, ends m V B E q z * ends m V B E r z) = sewn m V B q r := by
  unfold sewn
  rw [← pair_faces m B E hE (q (deep m)) (r (deep m)),
    ← pair_faces m B E hE (fun i => q i (deep m)) (fun i => r i (deep m)),
    Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ends]
  ring

private theorem dot_sum {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℝ) (w : ℝ) :
    (∑ z, (w * ∑ i, A i z) * (w * ∑ i, A i z)) =
      w^2 * ∑ i, ∑ j, ∑ z, A i z * A j z := by
  calc
    _ = w^2 * ∑ z, ∑ i, ∑ j, A i z * A j z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_mul_mul_comm w _ w,← pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hV hE in
theorem norm_sq :
    let J := close (blade m V B E)
    (J*Jᵀ).trace = board m V B := by
  dsimp only
  rw [trace_close_eq]
  simp only [dotProduct,kernel m V B E hV hE]
  rw [dot_sum (ends m V B E)]
  simp only [sew m V B E hE,board]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner
end
