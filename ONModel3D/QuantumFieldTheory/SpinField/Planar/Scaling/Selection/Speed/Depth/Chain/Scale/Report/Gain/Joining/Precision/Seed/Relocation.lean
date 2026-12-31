module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Position

/-! Choose a kernel on one support. Pull its input back and translate
both outputs forward. The original constant works at every translate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration
open Acceleration.Support (Fiber slide measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
  {η θ : Wide} {x y z : Site}

open Acceleration.Start (shift_size size_translate)

namespace Bare

def relocate (D : Bare F u r X η θ B) (e : Register.shift z X = Y) :
    Bare F u r Y η θ B where
  run a i w := N.reindex (position e) (measurable_position e)
    (D.run a i (slide (back e) w))
  one := D.one
  room := D.room
  test a i f := (D.test a i (N.pre (position e) (measurable_position e) f)).comp
    (measurable_slide (back e))
  cost a ha hb i w := by
    refine (N.reindex_bound _ _ _).trans ((D.cost a ha hb i _).trans ?_)
    have hs : Slot.size F (slide (back e) w).val = Slot.size F w.val :=
      size_translate _ _ _
    rw [hs, shift_size e]

theorem relocate_run (D : Bare F u r X η θ B) (e : Register.shift z X = Y)
    (a : Wide) (i : ℕ) (w : Fiber F u r X) :
    (D.relocate e).run a i (slide e w) =
      N.reindex (position e) (measurable_position e) (D.run a i w) := by
  simp only [relocate, slide_back]

def Covariant (e : Register.shift z X = Y) (D : Bare F u r X η θ B)
    (E : Bare F u r Y η θ B) : Prop :=
  ∀ a i w, E.run a i (slide e w) =
    N.reindex (position e) (measurable_position e) (D.run a i w)

theorem common (D : Bare F u r X η θ B) (e : Register.shift x X = Y)
    (f : Register.shift y X = Z) (g : Register.shift z Y = Z) (h : z + x = y) :
    Covariant g (D.relocate e) (D.relocate f) := by
  intro a i w
  have hb : -y + z = -x := by rw [← h, neg_add_rev, add_assoc, neg_add_cancel, add_zero]
  change N.reindex (position f) (measurable_position f)
      (D.run a i (slide (back f) (slide g w))) =
    N.reindex (position g) (measurable_position g)
      (N.reindex (position e) (measurable_position e) (D.run a i (slide (back e) w)))
  rw [slide_comp g (back f) (back e) hb]
  apply N.ext
  intro test
  simp only [N.eval_reindex]
  refine congrArg (N.eval _ _) (Table.ext fun p => ?_)
  simp only [N.pre_apply, position_comp e g f h]

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
