module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Word
import Mathlib.Tactic.Ring

/-! Unpad the two finite templates against arbitrary scalar functions of
the ordered patterns. The direct and inverted normalizations are kept
inside the two linear functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark.Group (pattern)
open Mark.Orbit (polarity)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ}
open Eliminate (Label low averaged turnList turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

def frontPrice (b : Mark.Book κ) (f : Flow.Pattern → ℝ) (w : Label b.lo b.hi) :=
  (Pattern.direct w).stripUnit b.base b.unit * f (Pattern.direct w)

def rearPrice (b : Mark.Book κ) (f : Flow.Pattern → ℝ) (w : Mobius.Table.Outside) :=
  (Pattern.reflectFactor w b.base * (Pattern.inverted w).stripUnit b.base b.unit) *
    f (Pattern.inverted w)

theorem front_read (b : Mark.Book κ) (f : Flow.Pattern → ℝ) (j : κ) :
    (∑ i, b.ends.right j i * f (b.ends.inner i)) =
      linearCombination ℝ (frontPrice b f) (b.left j) := by
  let v := fun i => Ends.takeInner b.left b.right b.base b.unit j i *
    f (Ends.inward b.left b.right i)
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm v).trans ?_
  rw [Fintype.sum_sum_type,Finsupp.linearCombination_apply,Finsupp.sum]
  simp only [v,Ends.takeInner,Ends.inward,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,add_zero,smul_eq_mul,mul_assoc]
  let t (w : Label b.lo b.hi) := b.left j w * frontPrice b f w
  change (∑ w : Ends.book b.left, t w.val) = ∑ w ∈ (b.left j).support, t w
  rw [sum_coe_sort _ t]
  symm
  refine sum_subset (Ends.support_book b.left j) fun w _ hw => ?_
  rw [show t w = b.left j w * _ from rfl,Finsupp.notMem_support_iff.mp hw,zero_mul]

theorem rear_read (b : Mark.Book κ) (f : Flow.Pattern → ℝ) (j : κ) :
    (∑ i, b.ends.left j i * f (b.ends.outer i)) =
      linearCombination ℝ (rearPrice b f) (b.right j) := by
  rw [Lag.Axis.from_book,Finsupp.linearCombination_apply,Finsupp.sum]
  simp only [Lag.Axis.weight,Mark.Book.right_unit,smul_eq_mul]
  let t (w : Mobius.Table.Outside) := b.right j w *
    (Pattern.reflectFactor w b.base * (Pattern.inverted w).stripUnit b.base b.unit) *
    f (Pattern.inverted w)
  change (∑ w : (b.right j).support, t w.val) = _
  rw [sum_coe_sort _ t]
  exact sum_congr rfl fun w _ => mul_assoc _ _ _

theorem label_action {a z : ℝ} (g : Group3) (j : κ)
    {v c₀ : κ → Label a z →₀ ℝ} (hv : v = averaged s.system s.orthogonal e c₀)
    (f : Label a z → ℝ) :
    (∑ i, rotation s e g i j * linearCombination ℝ f (v i)) =
      linearCombination ℝ (fun w : Label a z =>
        factor g.2 w.val.label * f (Eliminate.turned g w)) (v j) := by
  have ht := turnList_averaged s.system s.orthogonal e c₀ g j
  rw [← hv] at ht
  calc
    _ = linearCombination ℝ f (turnList g (v j)) := by
      rw [ht,map_sum]
      exact sum_congr rfl fun i _ => by rw [rotation_apply,map_smul,smul_eq_mul]
    _ = _ := by
      rw [turnList,Finsupp.linearCombination_apply _ (v j),Finsupp.sum,map_sum,
        Finsupp.linearCombination_apply _ (v j),Finsupp.sum]
      refine sum_congr rfl fun w _ => ?_
      rw [map_smul,map_smul,Finsupp.linearCombination_single,one_smul]
      simp only [smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
