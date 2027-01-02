module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Conjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same degree-zero inverse in every direction. Shrinking the
test radius gives a polynomial bound for the inverse and its rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] {k : ℕ} {P K E : ℝ}
    {A B D : Matrix κ κ Direction} {T : Matrix κ κ ℝ}

local notation "d" => (Fintype.card κ:ℝ)

def dualPrice (κ : Type) [Fintype κ] (k : ℕ) (K P : ℝ) :=
  (1 + (Fintype.card κ:ℝ)^2) * ((1+2*(Fintype.card κ:ℝ)^2*K*P)^k * (2*K))

theorem dual_bound (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hD : D * B = 1) (hd : Entries realNorm (D.map (coeff 0)) K)
    (hB : Entries (testNorm k 1) B P) (ht : ∀ i j, |T i j| ≤ 1) :
    Entries (testNorm k 1) D (dualPrice κ k K P) ∧
    Entries (testNorm k 1) (conjugate T D) (dualPrice κ k K P) := by
  have hi : D.map (coeff 0) * B.map (coeff 0) = 1 := by
    have hh := congrArg constantCoeff.mapMatrix hD
    rw [map_mul,map_one,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
      ← coeff_zero_eq_constantCoeff] at hh
    exact hh
  have he : D = Arm.inverse B := left_inv_eq_right_inv hD (Arm.inverse_spec B _ hi)
  let a := 1+2*d^2*K*P
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hu := zero_lt_one.trans_le ha
  have hs : d^2*K*(a⁻¹*P) ≤ 1/2 := by
    rw [mul_left_comm,inv_mul_le_iff₀ hu]
    unfold a
    linarith
  have h := Arm.inverse_bound hi hd hB (inv_pos.mpr hu) (inv_le_one_of_one_le₀ ha) hs
  rw [inv_inv,← he] at h
  have hz : 0 ≤ a^k * (2*K) := by positivity
  constructor
  · exact fun i j => (h i j).trans (le_mul_of_one_le_left hz
      (le_add_of_nonneg_right (sq_nonneg d)))
  exact fun i j => (conjugate_bound ht h i j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
