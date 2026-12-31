module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Price

/-! On the fixed law, every homogeneous finite posterior coefficient
converges in every weighted moment to the corresponding directional
coefficient of the stationary prediction. -/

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

open Critical
open Letter.Packet.Field (Model)
open Contact (model_positive)
open LocalTest (Predicts weight_box)
open Insertion (read supported_read)

variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A) {T : Axis.Kernel v}

theorem limit (ht : ∀ X hx, Predicts (weight_box v.estimates X hx) cubes.box (T X))
    (x : Axis.State v) (k n : ℕ) (f : Test A n) (a p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ h : n ≤ s,
      Moment.size v.fixed a p
        (inject v.fixed s (Update.posterior v.interior (model_positive v) s k
          (canon (model_positive v) x.val.val) (lift h f)) -
          T (ray (v.U.I v.fixed x)) (Finsupp.single () k) (inject v.fixed n f)).val < ε := by
  let y := v.U.I v.fixed x
  have he := on_ray v.screen v.homogeneous y (ht _ _) (inject v.fixed n f) (Finsupp.single () k)
  have h := close_size (fun s => supported_read (density v.estimates (trimmed v.fixed s y))
    (box s) (inject v.fixed n f) (Finsupp.single () k)) he a p hp
  filter_upwards [h.eventually (gt_mem_nhds hε)] with s hs
  intro hn
  rw [← trimmed_read v.interior (model_positive v) v.homogeneous v.estimates x.val f hn k]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
