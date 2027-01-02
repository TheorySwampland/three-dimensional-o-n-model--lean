module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Nesting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Word

/-! Reducing the footprint of a prescribed word to its actual sites preserves every symmetric measurement, even after lowering the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

variable {R : Finset Site} (h : R ⊆ X) (p : ↥R → A)

open Joining.Translation.Reversal.Origin (Arranged same_window window)
open Joining.Translation.Reversal.Direct.Stack (Same Symmetric)
open Acceleration.Start (price_damp)
variable {b : Wide}

theorem drop_same {x y : Space F u r X} (hw : b.val ≤ θ.val) (he : Same θ x y) :
    Same b (drop F u r X hw x) (drop F u r X hw y) := by
  intro f hf
  rw [drop,N.eval_push,N.eval_push]
  refine he _ fun i j hij => ?_
  rw [N.pull_apply,N.pull_apply,id_eq,id_eq,← mul_assoc,← mul_assoc,price_damp,price_damp,
    sub_sub_cancel]
  exact hf i j hij

omit [Fintype A] in
theorem fixed_active :
    Arranged θ (fixedLetter U p θ) (Seed.background S U (Seed.rest R) p) := by
  have h₀ := Arranged.layout θ (fixedLetter U p θ) (Seed.rest R) S.pos le_rfl S.protect S.small
  have he (i) : fixedLetter U p θ (Seed.rest R i).val =
      U (Seed.rest R i).val (p (Seed.rest R i)) := dite_eq_left (Seed.rest R i).property
  simp only [he] at h₀
  exact h₀

include S in
omit [Fintype A] in
theorem fixed_outside :
    Arranged θ (fixedLetter U p θ) (point θ (unit F (r/2) r (X \ R))) := by
  let P := fun _ : Site => point θ (unit F (r/2) r {0})
  have h₀ := Arranged.layout θ P (Seed.rest (X \ R)) S.pos le_rfl S.protect S.small
  unfold P at h₀
  rw [Acceleration.Support.Layout.product_point,Seed.assemble_unit] at h₀
  exact h₀.congr fun i hi => by rw [fixedLetter,dite_eq_right (mem_sdiff.mp hi).2]

omit [Fintype A] in
theorem fixed_small :
    Same θ ((Acceleration.Start.layout F S.pos le_rfl (Seed.rest X)).product θ S.protect S.small
      (fun i => fixedLetter U p θ (Seed.rest X i).val))
      (includeCell F r le_rfl h (Seed.background S U (Seed.rest R) p)) := by
  rw [← Seed.Append.extend_unit θ S.pos (le_refl (r/2)) h,extend_eq]
  exact (Arranged.layout θ (fixedLetter U p θ) (Seed.rest X) S.pos le_rfl S.protect S.small).same
    ((fixed_active S U p).glue (fixed_outside S U (X := X) p)
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
      (union_sdiff_of_subset h) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
