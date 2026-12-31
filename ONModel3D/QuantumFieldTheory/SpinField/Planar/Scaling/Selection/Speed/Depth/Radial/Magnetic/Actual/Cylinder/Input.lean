module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Linear

/-! Moving data entering one homogeneous update. Both components
are stable under the finite linear combinations used in a jet. -/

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


structure Input (v : Model Q Δ m A) (l : Filter I) (p p' : I → Letters A)
    (P : ∀ i, Pair A (s i)) (X : Axis.State v) (g : Module.Dual ℝ (regular v.fixed)) : Prop where
  bounds : Uniform l p p' P
  field : LayersLimit l (fun i => (P i).1) (canon (model_positive v) X.val.val)
  row : Realizes l (fun i => (P i).2) g
  controlled : Controlled g

theorem Input.smul (h : Input v l p p' P X g) (c : ℝ) :
    Input v l p p' (fun i => c • P i) (c • X) (c • g) := by
  refine ⟨h.bounds.smul c,?_,h.row.smul c,?_⟩
  · intro r y
    change Tendsto _ l (𝓝 (Jet.canonical (model_positive v) (c • X.val.val) r y))
    rw [map_smul]
    exact (h.field r y).const_smul c
  have hm : Letter.Period.Local.Control.Bound (fun x => ‖g x‖) := h.controlled
  exact (hm.smul (norm_nonneg c)).mono fun x => by
    rw [LinearMap.smul_apply,norm_smul]

theorem Input.sum {J : Type} (S : Finset J)
    {P : J → ∀ i, Pair A (s i)} {X : J → Axis.State v} {g : J → Module.Dual ℝ (regular v.fixed)}
    (h : ∀ j ∈ S, Input v l p p' (P j) (X j) (g j)) :
    Input v l p p' (fun i => ∑ j ∈ S, P j i) (∑ j ∈ S, X j) (∑ j ∈ S, g j) := by
  refine ⟨Uniform.sum S (fun j hj => (h j hj).bounds),?_,?_,?_⟩
  · intro r y
    change Tendsto (fun i => (∑ j ∈ S, P j i).1 r y) l
      (𝓝 (Jet.canonical (model_positive v) (∑ j ∈ S, X j).val.val r y))
    simp only [Prod.fst_sum,Submodule.coe_sum,map_sum,Finset.sum_apply]
    exact tendsto_finsetSum S fun j hj => (h j hj).field r y
  · simp only [Prod.snd_sum]
    exact Realizes.sum S (fun j hj => (h j hj).row)
  have hm : Letter.Period.Local.Control.Bound (fun x => ∑ j ∈ S, ‖g j x‖) :=
    Letter.Period.Local.Control.Bound.sum (u := fun j x => ‖g j x‖) fun j hj => (h j hj).controlled
  exact hm.mono fun x => by rw [LinearMap.sum_apply]; exact norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
