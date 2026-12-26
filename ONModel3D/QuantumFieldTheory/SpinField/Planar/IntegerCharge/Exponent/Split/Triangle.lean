module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! The exchange uses one fixed anchor for every two-point factor.
Averaging its intermediate site over a common finite set reduces the
split pair to the two diagonal charges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling.Collision
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)
open Dipole (corr corr_dipole corr_leg)

variable {ν : State}

theorem triangle (hν : IsFreeBoundaryState betaChi ν) (x y u v w : Site) :
    U ν x y u v * twoPoint ν (x-w) ≤
      U ν x y w v * twoPoint ν (x-u) + U ν x y u w * twoPoint ν (x-v) := by
  have hU (a b : Site) :
      U ν x y a b = corr ν (evaluation x * evaluation y / (evaluation a * evaluation b)) := rfl
  rw [hU,hU,hU,← corr_dipole hν x w,← corr_dipole hν x u,← corr_dipole hν x v]
  refine (corr_leg hν _ _ w [y] [u,v] ?_).trans_eq ?_
  · simp only [labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero]
  congr 3 <;> apply Additive.ofMul.injective <;> simp only [ofMul_div,ofMul_mul] <;> abel

theorem average {x y u v : Site} (hν : IsFreeBoundaryState betaChi ν) {A B L : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) {E : Finset Site} (hc : 0 < (E.card : ℝ))
    (hl : ∀ w ∈ E, A ≤ twoPoint ν (x-w))
    (hu : twoPoint ν (x-u) ≤ B) (hv : twoPoint ν (x-v) ≤ B)
    (hu' : L * (∑ w ∈ E, U ν x y u w) ≤ E.card * U ν x y u u)
    (hv' : L * (∑ w ∈ E, U ν x y v w) ≤ E.card * U ν x y v v) :
    L * A * U ν x y u v ≤ B * (U ν x y u u + U ν x y v v) := by
  have hp (w : Site) (hw : w ∈ E) :
      U ν x y u v * A ≤ (U ν x y v w + U ν x y u w) * B := by
    have ht := triangle hν x y u v w
    rw [show U ν x y w v = U ν x y v w from Bridge.fourPoint_comm_right ν x y w v] at ht
    rw [add_mul]
    exact (mul_le_mul le_rfl (hl w hw) hA.le (nonneg hν x y u v)).trans
      (ht.trans (add_le_add (mul_le_mul_of_nonneg_left hu (nonneg hν x y v w))
        (mul_le_mul_of_nonneg_left hv (nonneg hν x y u w))))
  have ht := Finset.sum_le_sum hp
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,Finset.sum_add_distrib] at ht
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left ht hL.le,
    mul_le_mul_of_nonneg_left (add_le_add hu' hv') hB.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
