module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Fixed
import Mathlib.Tactic.Positivity

/-! Average the transposed band action on a measured column. The bound
for one rotated entry already bounds the difference from the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Finset Network Network.Flow
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter.Restart.Symmetry (Group3)
open Grade.Fixed (fold spread)
open scoped Classical Matrix

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (q : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p))
    {P : ι × κ → ℝ} {S : κ × ι → ℝ}

theorem average
    (hP : P = Frame.array (fold s e q)) (hS : S = Frame.array (spread s e q))
    (v : κ → ℝ) (c : κ) :
    (∑ a, S (c,a) * ∑ i, P (a,i) * v i) =
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g : Group3, ∑ i, rotation s e g i c * v i := by
  have ha : (array S * array P)ᵀ = array S * array P := by
    rw [hP,hS,fold_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hb : (Fintype.card Group3:ℝ)⁻¹ • ∑ g, rotation s e g = array S * array P := by
    rw [hP,hS,reynolds s e q]
  have h (i) : (array S * array P) c i =
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g, rotation s e g i c := by
    rw [← ha,Matrix.transpose_apply,← hb,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have ht : (∑ a, S (c,a) * ∑ i, P (a,i) * v i) =
      ∑ i, (array S * array P) c i * v i := by
    simp only [Matrix.mul_apply,array,Matrix.of_apply,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [ht,sum_comm (f := fun g i => rotation s e g i c * v i),mul_sum]
  exact sum_congr rfl fun i _ => by rw [h,mul_assoc,sum_mul]

theorem restore
    (hP : P = Frame.array (fold s e q)) (hS : S = Frame.array (spread s e q))
    {v : κ → ℝ} {r : ℝ}
    (h : ∀ g : Group3, ∀ c, |v c - ∑ i, rotation s e g i c * v i| ≤ r) (c : κ) :
    |v c - ∑ a, S (c,a) * ∑ i, P (a,i) * v i| ≤ r := by
  let d := (Fintype.card Group3:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : v c - ∑ a, S (c,a) * ∑ i, P (a,i) * v i =
      d⁻¹ * ∑ g : Group3, (v c - ∑ i, rotation s e g i c * v i) := by
    rw [average s e q hP hS,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub]
    unfold d
    rw [inv_mul_cancel_left₀ hd.ne']
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hd)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun g _ => h g c)) (inv_pos.mpr hd).le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hd.ne' r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
