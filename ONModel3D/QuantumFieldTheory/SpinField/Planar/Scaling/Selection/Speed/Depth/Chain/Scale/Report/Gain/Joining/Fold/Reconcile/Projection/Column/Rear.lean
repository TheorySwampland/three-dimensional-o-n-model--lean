module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Long

/-! Move the transposed matrix onto the list of outer markers, with
the original finite weights and without introducing padded labels into
the error bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (factor sector)
open Mark.Group (pattern)
open Eliminate (low averaged)
open Grade.Fixed (fold spread)
open Lag.Axis (observable list rear)
open scoped Classical

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    {F : Frame κ}

theorem rear_turn (he : F.ends = b.ends)
    (hd : b.right = averaged sp.system sp.orthogonal e d) (a : Group3) (c : κ)
    (r : Spacing) (f : List Signal.Mark → ℝ) :
    (∑ i, rotation sp e a i c * rear b i r f) =
      ∑ w : (b.outer c).support, Lag.Axis.weight b c w *
        tested a (fun v => f (list b.unit r v)) (Pattern.inverted w.val) := by
  have ht := rear_action sp e he hd a c (fun v => f (list b.unit r v))
  rw [he] at ht
  refine Eq.trans ?_ (ht.trans (Lag.Axis.from_book b _ c))
  exact sum_congr rfl fun i _ => congrArg (rotation sp e a i c * ·)
    (Lag.Axis.from_book b (fun v => f (list b.unit r v)) i).symm

variable {ι : Type} [Fintype ι] (q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p))
    {P : ι × κ → ℝ} {S : κ × ι → ℝ}

theorem projected (hP : P = Frame.array (fold sp e q)) (hS : S = Frame.array (spread sp e q))
    (he : F.ends = b.ends) (hd : b.right = averaged sp.system sp.orthogonal e d)
    (r : Spacing) (f : List Signal.Mark → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ a : Group3, ∀ c, ∀ w : (b.outer c).support,
      let v := Pattern.inverted w.val
      |r.val^3 * (f (list b.unit r v) - factor a.2 v.color * f (list b.unit r (pattern a v)))| ≤ E)
    (c : κ) :
    |r.val^3 * rear b c r f - ∑ i, S (c,i) * ∑ j, P (i,j) * (r.val^3 * rear b j r f)| ≤
      Lag.Cross.weight b * E := by
  refine restore sp e q hP hS (v := fun i => r.val^3 * rear b i r f) ?_ c
  intro a z
  have hw : ∑ w : (b.outer z).support, |Lag.Axis.weight b z w| ≤ Lag.Cross.weight b :=
    Lag.Cross.weight_le b z
  simp_rw [mul_left_comm (rotation sp e a _ z) (r.val^3)]
  rw [← mul_sum,rear_turn sp e he hd,← mul_sub,rear,← sum_sub_distrib,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hE)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => ?_)
  rw [← mul_sub,mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h a z w) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
