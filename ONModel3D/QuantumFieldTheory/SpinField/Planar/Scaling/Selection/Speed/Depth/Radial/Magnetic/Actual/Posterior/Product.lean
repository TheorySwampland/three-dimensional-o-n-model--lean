module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Result

/-! The cylinder injection intertwines pointwise products and
the normalized reverse step on the complete fine block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

theorem inject_one (e : Estimates hk) (n : ℕ) :
    inject hk n 1 = ⟨_,LocalTest.regular_one e⟩ :=
  Subtype.ext (Feedback.expand_one q (box n))

theorem inject_mul (hk : K.push q = q) (f g : Test A n) :
    times (inject hk n f) (inject hk n g) = inject hk n (f*g) := by
  apply Subtype.ext
  refine Lp.ext ((LocalTest.times_ae _ _).trans ?_)
  exact ((Meet.Terminal.evaluate_word q (box n) f).mul
    (Meet.Terminal.evaluate_word q (box n) g)).trans
    (Meet.Terminal.evaluate_word q (box n) (f*g)).symm

open Meet.Taylor (table kernel)

theorem step (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (e : Estimates hk) (f : Test A (combine s m)) :
    finite_step e (box s) (inject hk (combine s m) f) =
      inject hk s (fun y => ((table q hq (box (combine s m))).posterior
        (kernel (Meet.Terminal.support hc s)) y).mean f) := by
  apply Subtype.ext
  change Meet.Reading.Reverse.stage (source hk) K q (box s)
    ((Hilbert.tests q).expand _ f) = (Hilbert.tests q).expand _ _
  rw [Meet.Reading.Reverse.stage,Meet.Reading.Reverse.box_apply]
  exact congrArg ((Hilbert.tests q).expand (box s)) (funext fun y =>
    (Meet.Taylor.reverse (source hk) (Meet.Terminal.support hc s) y f).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
