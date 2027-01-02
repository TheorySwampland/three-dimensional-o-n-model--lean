module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Uniform
import Mathlib.Tactic.Ring

/-! A fixed real change of basis acts coefficient by coefficient on a
power series matrix. Conjugation preserves multiplication, including
the two exact identities for the formal inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] {k : ℕ} {P K E : ℝ}
    {A B D : Matrix κ κ Direction} {T : Matrix κ κ ℝ}

def conjugate (T : Matrix κ κ ℝ) (A : Matrix κ κ Direction) :=
  (T.map C)ᵀ * A * T.map C

theorem coefficient_conjugate (T : Matrix κ κ ℝ) (A : Matrix κ κ Direction) (i : ℕ) :
    (conjugate T A).map (coeff i) = turned T (A.map (coeff i)) := by
  ext a b
  simp only [conjugate,turned,Matrix.map_apply,Matrix.mul_apply,Matrix.transpose_apply,
    map_sum,coeff_C_mul,coeff_mul_C]

theorem conjugate_mul (hT : T * Tᵀ = 1) (A B : Matrix κ κ Direction) :
    conjugate T (A*B) = conjugate T A * conjugate T B := by
  have ho : T.map C * (T.map C)ᵀ = 1 := by
    change T.map C * ((Tᵀ).map C) = 1
    rw [← Matrix.map_mul,hT]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  unfold conjugate
  conv_rhs =>
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (T.map C),ho,mul_one]
  rw [mul_assoc _ A B]

theorem conjugate_one (hT : T * Tᵀ = 1) : conjugate T 1 = 1 := by
  rw [conjugate,mul_one]
  apply mul_eq_one_comm.mp
  change T.map C * ((Tᵀ).map C) = 1
  rw [← Matrix.map_mul,hT]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem conjugate_bound (ht : ∀ i j, |T i j| ≤ 1) (hA : Entries (testNorm k 1) A P) :
    Entries (testNorm k 1) (conjugate T A) ((Fintype.card κ : ℝ)^2 * P) := by
  have hh : Entries (testNorm k 1) (T.map C) 1 := by
    intro i j
    rw [Matrix.map_apply,testNorm,radius_C,realNorm_eq]
    exact ht i j
  have hh' : Entries (testNorm k 1) (T.map C)ᵀ 1 := fun i j => hh j i
  exact fun i j => (((hh'.mul hA).mul hh) i j).trans_eq (by ring)

open Network
open Network.Eliminate (low)
open Recovery.Letter.Restart.Symmetry (Group3)

theorem rotation_bound {Q : FieldLaw 2} {p Δ : ℝ} (s : Flow.Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ p)) (g : Group3) (i j : κ) :
    |rotation s e g i j| ≤ 1 := by
  rw [rotation_apply]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Eliminate.bandTurn_norm,e.orthonormal.1,e.orthonormal.1,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
