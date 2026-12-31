module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross

/-! Pull a coarse unit test back to the whole fine word. Its Hilbert
norm is at most one, independently of the number of coarse words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical

open Recovery.Layer.Band.Tree (combine group)
open UniqueCFT.Report (Law)
open scoped RealInnerProductSpace

variable {A B U : Type} [Fintype B] {m n r R R' L L' : ℕ}
    {H : Word A m → Law B} {i : Site}

def lifted (H : Word A m → Law B) (f : Word B r → ℝ) (x : Word A (combine r m)) :=
  (batch H (group A r m x)).mean f

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

theorem lifted_norm (hp : ∀ S x, 0 < entries p S x)
    (H : Word A m → Law B) {f : Word B r → ℝ} (hf : ∀ y, |f y| = 1) :
    ‖(Hilbert.tests p).expand (box (combine r m)) (lifted H f)‖ ≤ 1 := by
  have hu : Moment (Meet.Taylor.table p hp (box (combine r m))) 2 1 (lifted H f) :=
    Moment.uniform _ _ zero_le_one fun x =>
      Law.abs_mean_bound (batch H (group A r m x)) fun y => (hf y).le
  have hv := hu.expand (by decide)
  exact (Meet.Reading.Orbit.Moment.two_le le_rfl hv.1).trans hv.2

variable [Fintype U] {K : Word A m → Law U} {b : U → B}

theorem paired (h : combine r m ≤ n) (hp : ∀ S x, 0 < entries p S x)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (f : Word B r → ℝ) (g : Word A n → ℝ) :
    (Tile.experiment h hp K).mean (fun x => f (lastWord b (Tile.record h x).1) * g x.1) =
      ⟪(Hilbert.tests p).expand (box (combine r m)) (lifted H f),
        (Hilbert.tests p).expand (box n) g⟫ := by
  rw [Tile.experiment,attach_mean,Meet.Reading.Tests.expand_refine _
    (Critical.Cut.box_subset h),← Meet.Fisher.expand_pair hp]
  refine congrArg (Meet.Taylor.table p hp (box n)).mean (funext fun x => ?_)
  let w := (Tile.separate h x).1
  change (batch K w).mean (fun y => f (b ∘ y) * g x) = (batch H w).mean f * g x
  rw [Law.mean_mul_const,(batch_image hK w).mean f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
