module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Turn

/-! The right projection onto invariant components is the average over the
same finite group used to prepare the two endpoint templates. -/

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

theorem fold_rotate (g : Group3) :
    array (Frame.array (fold s e u)) * rotation s e g = array (Frame.array (fold s e u)) := by
  have ho := mul_eq_one_comm.mp (rotation_orthogonal s e g)
  exact (congrArg (· * rotation s e g) (fold_fixed s e u g)).symm.trans
    (by rw [Matrix.mul_assoc,ho,Matrix.mul_one])

theorem project_fixed (x : κ → ℝ) :
    spread s e u (fold s e u (project s e x)) = project s e x := by
  let v := (chart e).symm (project s e x)
  have hv : chart e v = project s e x := (chart e).apply_symm_apply _
  have h : v.val ∈ fixed s.system s.orthogonal := by
    intro g
    apply congrArg Subtype.val (show bandTurn s.system s.orthogonal g v = v from ?_)
    apply (chart e).injective
    rw [hv]
    exact project_rotate s e g x
  exact (congrArg (fun z => spread s e u (fold s e u z)) hv.symm).trans
    ((Grade.Fixed.expand s e u h).trans hv)

theorem reynolds :
    (Fintype.card Group3:ℝ)⁻¹ • ∑ g, rotation s e g =
      array (Frame.array (spread s e u)) * array (Frame.array (fold s e u)) := by
  let A := (Fintype.card Group3:ℝ)⁻¹ • ∑ g, rotation s e g
  let P := array (Frame.array (fold s e u))
  let S := array (Frame.array (spread s e u))
  have ha (i j : κ) : A i j = project s e (Pi.single j 1) i := by
    simp only [A,project_apply,Matrix.smul_apply,Matrix.sum_apply,Pi.smul_apply,Finset.sum_apply]
    rfl
  have hp : P * A = P := by
    unfold A
    rw [Matrix.mul_smul,Matrix.mul_sum]
    simp only [P,fold_rotate,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0),one_smul]
  have hs : S * (P * A) = A := by
    ext i j
    have h := congrFun (project_fixed s e u (Pi.single j 1)) i
    rw [Flow.apply_eq_sum] at h
    simp only [Matrix.mul_apply,ha]
    simpa only [Flow.apply_eq_sum,S,P,array,Matrix.of_apply,Frame.array] using h
  rw [hp] at hs
  exact hs.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
