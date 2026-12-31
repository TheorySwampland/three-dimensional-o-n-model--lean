module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Signed

/-! A single geometric bound pays for the finite columns and the scalar
vacuum series at every order. It does not depend on the occupied sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

structure Coefficients (F : Frame κ) (M : ℝ) where
  arm : ℕ → Fin F.ends.count → ℝ
  vacuum : ℕ → ℝ
  one : 1 ≤ M
  arm_le : ∀ j i, |arm j i| ≤ M^(j+1)
  vacuum_le : ∀ j, |vacuum j| ≤ M^(j+1)

def majorant (F : Frame κ) (T b r M : ℝ) :=
  M * max 1 ((∑ i, armCost F i T b r) + vacuumCost F T b r)

theorem majorant_one (F : Frame κ) (T b r : ℝ) {M : ℝ} (h : 1 ≤ M) :
    1 ≤ majorant F T b r M :=
  one_le_mul_of_one_le_of_one_le h (le_max_left _ _)

namespace Placement

variable {M : ℝ} (p : Placement F u r U T b)

include p in
theorem armCost_nonneg (i : Fin F.ends.count) : 0 ≤ armCost F i T b r :=
  mul_nonneg (bill_pos F p.cap_pos p.spacing).le
    (mul_nonneg (charge_pos F i p.fraction b).le (by norm_num))

include p in
theorem signedCost_bound (d : Coefficients F M) (j : ℕ) :
    signedCost F T b r (d.arm j) (d.vacuum j) ≤ (majorant F T b r M)^(j+1) := by
  let A := (∑ i, armCost F i T b r) + vacuumCost F T b r
  have h : A ≤ (max 1 A)^(j+1) :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero _))
  rw [majorant,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (pow_nonneg (zero_le_one.trans d.one) (j+1)))
  dsimp only [signedCost,A]
  rw [abs_neg,mul_add,Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (d.arm_le j i) (p.armCost_nonneg i))
    (mul_le_mul_of_nonneg_right (d.vacuum_le j) (p.subtract ∅).row.nonneg)

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
