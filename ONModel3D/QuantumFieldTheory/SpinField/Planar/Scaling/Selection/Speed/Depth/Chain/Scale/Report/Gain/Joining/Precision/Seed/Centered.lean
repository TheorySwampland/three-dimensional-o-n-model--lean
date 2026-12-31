module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Locality

/-! Choose only one position-resolved kernel per orbit. The lexicographic
minimum selects the same representative for every translated support. -/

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

open Precision.Count (Connected)
open Register (anchor)

namespace Bare

variable {H : ℝ}

def centered (X : Finset Site) : Finset Site := Register.shift (-anchor X) X

theorem restore (X : Finset Site) :
    Register.shift (anchor X) (centered X) = X := by
  simpa only [centered, neg_neg] using Register.shift_cancel (-anchor X) X

theorem anchor_centered (hx : X.Nonempty) : anchor (centered X) = 0 := by
  rw [centered, Register.anchor_shift _ hx, neg_add_cancel]

theorem centered_eq (e : Register.shift z X = Y) (hx : X.Nonempty) :
    centered X = centered Y := by
  subst Y
  rw [centered, centered, Register.anchor_shift _ hx]
  unfold Register.shift
  rw [Carrier.Balance.move_twice, neg_add_rev, add_assoc, neg_add_cancel, add_zero]

structure Rooted (F : Frame κ) (u r H : ℝ) (η θ : Wide) (B : ℝ) where
  kernel : ∀ X, Connected H X → anchor X = 0 → Bare F u r X η θ B
  located : ∀ X h h₀, (kernel X h h₀).Located

namespace Rooted

variable (D : Rooted F u r H η θ B)

def atSupport (X : Finset Site) (h : Connected H X) : Bare F u r X η θ B :=
  (D.kernel (centered X) (Register.shifted h _) (anchor_centered h.1)).relocate (restore X)

theorem located_at (h : Connected H X) : (D.atSupport X h).Located :=
  (D.located _ _ _).relocate (restore X)

theorem run_at (h : Connected H X) (a : Wide) (i : ℕ) (w : Fiber F u r (centered X)) :
    (D.atSupport X h).run a i (slide (restore X) w) =
      N.reindex (position (restore X)) (measurable_position (restore X))
        ((D.kernel (centered X) (Register.shifted h _) (anchor_centered h.1)).run a i w) :=
  relocate_run _ _ _ _ _

theorem covariant (e : Register.shift z X = Y) (hx : Connected H X) (hy : Connected H Y) :
    Covariant e (D.atSupport X hx) (D.atSupport Y hy) := by
  have ha : z + anchor X = anchor Y := by rw [← e, Register.anchor_shift _ hx.1]
  have aux {U V : Finset Site} (he : U = V) (hu : Connected H U) (hv : Connected H V)
      (a : anchor U = 0) (b : anchor V = 0)
      (f : Register.shift (anchor X) U = X) (g : Register.shift (anchor Y) V = Y) :
      Covariant e ((D.kernel U hu a).relocate f) ((D.kernel V hv b).relocate g) := by
    subst V
    exact common _ f g e ha
  exact aux (centered_eq e hx.1) (Register.shifted hx _) (Register.shifted hy _)
    (anchor_centered hx.1) (anchor_centered hy.1) (restore X) (restore Y)

end Rooted
end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
