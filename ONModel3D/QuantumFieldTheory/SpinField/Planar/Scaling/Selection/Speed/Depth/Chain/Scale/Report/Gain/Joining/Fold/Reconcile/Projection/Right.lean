module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Collect
import Mathlib.Tactic.Positivity

/-! The error in folding the second endpoint is the average of two-ended
rotation errors after folding the first endpoint. Only the fixed real
folding matrix enters the loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Critical Finset Network Network.Flow
open Network.Eliminate (low bandTurn)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed sector_finite)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Experiment.Price (rotate project project_apply project_rotate)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand fold spread)
open scoped RealInnerProductSpace Classical Matrix

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p))

def turned (R M : Matrix κ κ ℝ) := Rᵀ * M * R

def price (P : ι × κ → ℝ) := 1 + ∑ a, ∑ c, |P (a,c)|

theorem price_pos (P : ι × κ → ℝ) : 0 < price P := by unfold price; positivity

variable {P : ι × κ → ℝ} {S : κ × ι → ℝ}

theorem error_average
    (hP : P = Frame.array (fold s e u)) (hS : S = Frame.array (spread s e u))
    (M : Matrix κ κ ℝ) :
    array P * M * array S * array P - array P * M =
      (Fintype.card Group3:ℝ)⁻¹ • ∑ g, array P * (turned (rotation s e g) M - M) := by
  subst P S
  have h (g : Group3) :
      array (Frame.array (fold s e u)) * (turned (rotation s e g) M - M) =
        array (Frame.array (fold s e u)) * M * rotation s e g - array (Frame.array (fold s e u)) * M := by
    rw [Matrix.mul_sub,turned,← Matrix.mul_assoc,← Matrix.mul_assoc,fold_fixed]
  rw [Matrix.mul_assoc,← reynolds,Matrix.mul_smul,Matrix.mul_sum]
  simp only [h,sum_sub_distrib,smul_sub,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0),one_smul]

theorem row_error {D : Matrix κ κ ℝ} {E : ℝ}
    (h : ∀ i j, |D i j| ≤ E) (a : ι) (c : κ) :
    |(array P * D) a c| ≤ price P * E := by
  have hE := (abs_nonneg _).trans (h c c)
  have hP : (∑ i, |P (a,i)|) ≤ price P :=
    (single_le_sum (f := fun j => ∑ i, |P (j,i)|) (fun _ _ => by positivity)
      (mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP hE)
  rw [Matrix.mul_apply,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i c) (abs_nonneg _)

theorem right
    (hP : P = Frame.array (fold s e u)) (hS : S = Frame.array (spread s e u))
    {M : Matrix κ κ ℝ} {E : ℝ}
    (h : ∀ g i j, |(turned (rotation s e g) M - M) i j| ≤ E) (a : ι) (c : κ) :
    |(∑ b, (∑ t : κ × κ, M t.1 t.2 * (P (a,t.1) * S (t.2,b))) * P (b,c)) -
      (∑ d, P (a,d) * M d c)| ≤ price P * E := by
  simp only [collect P S (fun i j => M i j)]
  change |(array P * M * array S * array P - array P * M) a c| ≤ _
  rw [error_average s e u hP hS,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (Fintype.card Group3:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun g _ => row_error (P := P) (h g) a c)) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
