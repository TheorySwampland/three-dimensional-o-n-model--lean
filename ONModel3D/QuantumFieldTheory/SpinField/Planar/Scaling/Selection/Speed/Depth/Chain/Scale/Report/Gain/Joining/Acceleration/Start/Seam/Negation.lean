module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Ratio

/-! Select the additional row in the mixed family by subtracting the ordinary row at the chosen center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Count (Connected)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B C H : ℝ} {η θ : Wide} {X : Finset Site}
    (D : Bare F u r X η θ B)

def neg : Bare F u r X η θ B where
  run a j w := -D.run a j w
  one := D.one
  room := D.room
  test a j f := by
    simp only [map_neg,_root_.neg_apply]
    exact (D.test a j f).neg
  cost a ha hb j w := by
    rw [norm_neg]
    exact D.cost a ha hb j w

theorem neg_located (h : D.Located) : D.neg.Located := by
  intro a j w f hf
  simp only [neg,map_neg,_root_.neg_apply,h a j w f hf,neg_zero]

theorem neg_natural (h : D.Natural) : D.neg.Natural := by
  intro a b ha hab hb j w
  simp only [neg,map_neg,h a b ha hab hb j w,smul_neg]

namespace Rooted

variable (I : Rooted F u r H η θ B) (J : Rooted F u r H η θ C)

def neg : Rooted F u r H η θ B where
  kernel X h h₀ := (I.kernel X h h₀).neg
  located _ _ _ := neg_located _ (I.located _ _ _)

theorem neg_run (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    (I.neg.atSupport X hx).run a j w = -(I.atSupport X hx).run a j w := by
  simp only [atSupport,relocate,neg,Bare.neg,map_neg]

theorem recover_add (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((I.add (I.neg.add J)).atSupport X hx).run a j w = (J.atSupport X hx).run a j w := by
  rw [add_run,add_run,neg_run,add_neg_cancel_left]

end Rooted
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
