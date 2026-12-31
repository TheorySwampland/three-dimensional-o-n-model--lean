module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Localized

/-! Choose a single localized row on each centered support. For a family
that already commutes with translations, centering recovers the exact
original action, including the recorded position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Acceleration.Support (Fiber)
open Precision.Count (Connected)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H B : ℝ} {η θ : Wide}

namespace Bare

theorem back_slide {X Y : Finset Site} {z : Site} (e : Register.shift z X = Y)
    (w : Fiber F u r Y) : Support.slide e (Support.slide (back e) w) = w := by
  rw [slide_comp (back e) e (Support.shift_zero Y) (add_neg_cancel _)]
  have h := slide_back (Support.shift_zero Y) w
  rwa [slide_comp (Support.shift_zero Y) (back (Support.shift_zero Y))
    (Support.shift_zero Y) (neg_add_cancel (0:Site))] at h

namespace Rooted

variable (h : η.val < θ.val) (hB : 1 ≤ B)

def ofRows (P : ∀ X, Connected H X → Register.anchor X = 0 →
    ∀ (_ : Wide) (j : ℕ), Start.Local.Row F u r X (B^(j+1))) : Rooted F u r H η θ B where
  kernel X hx h₀ := Bare.ofRows h hB (P X hx h₀)
  located X hx h₀ := located_ofRows h hB (P X hx h₀)

variable (P : ∀ X, ∀ (_ : Wide) (j : ℕ), Start.Local.Row F u r X (B^(j+1)))

theorem recover (hp : ∀ {z X Y} (e : Register.shift z X = Y),
    Covariant e (Bare.ofRows h hB (P X)) (Bare.ofRows h hB (P Y)))
    {X : Finset Site} (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((ofRows h hB (H := H) (fun Z _ _ => P Z)).atSupport X hx).run a j w =
      (P X a j).run w := by
  change ((Bare.ofRows h hB (P (centered X))).relocate (restore X)).run a j w = _
  let e := restore X
  exact (hp e a j (Support.slide (back e) w)).symm.trans
    (congrArg ((P X a j).run) (back_slide e w))

end Rooted
end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
