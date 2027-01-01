module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Mean

/-! Subtracting a constant changes only the zeroth layer. The same scalar works for every receiving box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon canon_sum layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Actual.Reverse (Test Row lift Cost normAt)
open Actual.Jet (Graded canonical)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {d D B : ℝ} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 700000


theorem fixed (r : ℕ) :
    (Hilbert.sample q hp).localize (box r) (Hilbert.tests q).one = (Hilbert.tests q).one := by
  rw [← expand_one q (box r)]
  exact (Hilbert.sample q hp).localize_expand (Subset.refl _) _

theorem canonical_one (r : ℕ) (x : Recovery.Letter.Word A r) :
    canonical hp (Hilbert.tests q).one r x = if r = 0 then 1 else 0 := by
  change canon hp (Hilbert.tests q).one r x = _
  cases r with
  | zero =>
    rw [canon,Chain.Scale.Report.Gain.Carrier.inner,sub_zero,
      (Hilbert.sample q hp).average_one,ite_eq_left rfl]
  | succ r =>
    rw [canon,Chain.Scale.Report.Gain.Carrier.inner,fixed,sub_self,map_zero,
      ite_eq_right (Nat.succ_ne_zero _)]

theorem layer (X : Hilbert q) (b : ℝ) (r : ℕ) (x : Recovery.Letter.Word A r) :
    canon hp (X - b • (Hilbert.tests q).one) r x =
      canon hp X r x - if r = 0 then b else 0 := by
  change canonical hp (X - b • (Hilbert.tests q).one) r x = canonical hp X r x - _
  rw [map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,canonical_one]
  split <;> simp

theorem invariant {X : Hilbert q} {β : Group3 →* Equiv.Perm A}
    (h : Update.Invariant β (canon hp X)) (b : ℝ) :
    Update.Invariant β (canon hp (X - b • (Hilbert.tests q).one)) := by
  intro r g x
  rw [layer,layer,h]

theorem constant_bound (k : ℕ) (d : ℝ) : Source.Bound q k d 1 (Hilbert.tests q).one := by
  have ht : normAt q (2*k) (1 : Test A 0) ≤ 1 :=
    Reverse.normAt_bound q _ zero_le_one (by intro x; simp)
  have hv := Source.Bound.word (d := d) (k := k) (p := q) (r := 0) (f := fun _ => 1) ht
  simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,expand_one] using hv

theorem bound {X : Hilbert q} (h : Source.Bound q k d D X) (b : ℝ)
    (hk : 1 ≤ k) (hd : 0 < d) :
    Source.Bound q k d (D+|b|) (X - b • (Hilbert.tests q).one) := by
  have hb := h.add ((constant_bound (q := q) k d).scale (-b)) hk hd
  simpa only [neg_smul,abs_neg,mul_one,sub_eq_add_neg] using hb

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
