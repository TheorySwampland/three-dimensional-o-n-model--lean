module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Limit

/-! The homogeneous potential coefficient has the same limit as
the posterior on the full block, divided by its total degree. -/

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

open Meet.Restart.Layer (block)
open Insertion (read Close crop)
open Critical
open Letter.Packet.Field (Model)
open Contact (model_positive)
open LocalTest (Predicts weight_box)

theorem potential_read (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hh : Homogeneous q) (e : Estimates hk) (x : regular hk) (s k : ℕ) :
    inject hk s (Update.potential hc hq s k (canon hq x.val)) =
      ((k:ℝ)+1)⁻¹ • read (density e (trimmed hk s x)) (box s)
        (Meet.Restart.Layer.block hk hh (crop hk s x)) (Finsupp.single () k) := by
  rw [Update.potential,map_smul,← central hk hh hq,trimmed,← energy_eq hk hh hq,
    vary_read hc hq]

variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A) {T : Axis.Kernel v}

theorem potential (ht : ∀ X hx, Predicts (weight_box v.estimates X hx) cubes.box (T X))
    (x : Axis.State v) (k : ℕ) :
    Tendsto (fun s => (inject v.fixed s (Update.potential v.interior (model_positive v) s k
      (canon (model_positive v) x.val.val))).val) atTop
      (𝓝 ((((k:ℝ)+1)⁻¹ • T (ray (v.U.I v.fixed x)) (Finsupp.single () k)
        (Meet.Restart.Layer.block v.fixed v.homogeneous (v.U.I v.fixed x))).val)) := by
  let y := v.U.I v.fixed x
  have hc := (test_block v.screen v.homogeneous y (ht _ _) (Finsupp.single () k)).smul
    ((k:ℝ)+1)⁻¹
  let z := ((k:ℝ)+1)⁻¹ • T (ray y) (Finsupp.single () k) (Meet.Restart.Layer.block v.fixed v.homogeneous y)
  have hh := hc.tends.add (tendsto_const_nhds (x := z.val))
  rw [zero_add] at hh
  refine hh.congr fun s => ?_
  rw [potential_read v.interior (model_positive v) v.homogeneous v.estimates]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
