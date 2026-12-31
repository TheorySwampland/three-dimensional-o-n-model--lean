module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical

/-! One physical step couples two moving bases to the fixed channel.
The required stationary input consists only of the two ray limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum layer_size)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open Critical
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

open Update (Layers)
open Chain.Scale.Report.Gain.Carrier.Contact (expand_add expand_smul)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update.Power (Pair)
variable {v} {Y : I → Layers A} {X : Axis.State v}

open Update.Power (Bound)
variable {p' : I → Letters A} {P P' : ∀ i, Pair A (s i)}

open Letter.Packet (Controlled)
variable {g : Module.Dual ℝ (regular v.fixed)}

open Actual.Update.Ring (Physical Step input input_two input_le)
open Actual.Update.Dual (reading)
open Meet.Restart.Layer (average block)
variable {T : Axis.Kernel v} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}


def operator (v : Model Q Δ m A) (T : Axis.Kernel v) (X : Axis.State v) (d : ℕ) :=
  T (Posterior.ray (v.U.I v.fixed X)) (Finsupp.single () d)

def vector (v : Model Q Δ m A) (T : Axis.Kernel v) (X : Axis.State v) (d : ℕ) :=
  ((d:ℝ)+1)⁻¹ • operator v T X d (Meet.Restart.Layer.block v.fixed v.homogeneous (v.U.I v.fixed X))

structure Station (v : Model Q Δ m A) (T : Axis.Kernel v) : Prop where
  approximate : ∀ (X : Axis.State v) (d : ℕ),
    Approximates v.interior v.fixed d (canon (model_positive v) X.val.val) (operator v T X d)
  potential : ∀ (X : Axis.State v) (d : ℕ), Tendsto (fun s =>
    (inject v.fixed s (Update.potential v.interior (model_positive v) s d
      (canon (model_positive v) X.val.val))).val) atTop (𝓝 (vector v T X d).val)

structure Bridge (v : Model Q Δ m A) (l : Filter I) (p p' : I → Letters A)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) : Prop where
  left : Base l p v.q
  right : Base l p' v.q
  physical : Physical ν η
  step : ∀ᶠ i in l, Step ν v.interior (p i) (p' i) η

theorem Realizes.add {F F' : ∀ i, Actual.Reverse.Row A (s i)}
    {g g' : Module.Dual ℝ (regular hk)} (h : Realizes l F g) (h' : Realizes l F' g') :
    Realizes l (fun i => F i + F' i) (g + g') := by
  intro n f
  rw [LinearMap.add_apply]
  refine ((h n f).add (h' n f)).congr' (.of_forall fun i => ?_)
  by_cases hi : n ≤ s i <;> simp [sample,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
