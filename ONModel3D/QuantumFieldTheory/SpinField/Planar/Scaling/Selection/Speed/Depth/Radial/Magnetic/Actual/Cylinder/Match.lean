module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Image

/-! Extraction by a finite Lagrange sum commutes with both limits. -/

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

open Update.Power (extract)
variable {P : ∀ i, Pair A (s i)} {g : Module.Dual ℝ (regular v.fixed)}

structure Match (v : Model Q Δ m A) (l : Filter I) (p : I → Letters A)
    (P : ∀ i, Pair A (s i)) (X : Axis.State v) (g : Module.Dual ℝ (regular v.fixed)) : Prop where
  field : Image v l p (fun i => (P i).1) X
  row : Realizes l (fun i => (P i).2) g

theorem Match.smul (h : Match v l p P X g) (c : ℝ) :
    Match v l p (fun i => c • P i) (c • X) (c • g) :=
  ⟨h.field.smul c,h.row.smul c⟩

theorem Match.sum {J : Type*} (S : Finset J) {P : J → ∀ i, Pair A (s i)}
    {X : J → Axis.State v} {g : J → Module.Dual ℝ (regular v.fixed)}
    (h : ∀ j ∈ S, Match v l p (P j) (X j) (g j)) :
    Match v l p (fun i => ∑ j ∈ S, P j i) (∑ j ∈ S, X j) (∑ j ∈ S, g j) := by
  constructor
  · simp only [Prod.fst_sum]
    exact Image.sum S (fun j hj => (h j hj).field)
  simp only [Prod.snd_sum]
  exact Realizes.sum S (fun j hj => (h j hj).row)

theorem Match.extract {P : ℝ → ∀ i, Pair A (s i)}
    {X : ℝ → Axis.State v} {g : ℝ → Module.Dual ℝ (regular v.fixed)}
    (h : ∀ t, Match v l p (P t) (X t) (g t)) (b n : ℕ) :
    Match v l p (fun i => extract b n (fun t => P t i)) (extract b n X) (extract b n g) := by
  unfold Update.Power.extract
  exact Match.sum _ fun j _ => (h j).smul (Update.Power.weight b n j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
