module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation

/-! A forward source is read after summing the layers. Comparing it
after the invariant projection also absorbs constants. -/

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


def Image (v : Model Q Δ m A) (l : Filter I) (p : I → Letters A)
    (Y : I → Layers A) (X : Axis.State v) :=
  ∃ y : regular v.fixed, v.U.C v.estimates y = X ∧
    Follows l p v.q (fun i => summed (p i) (Y i)) y.val ∧
    ∀ᶠ i in l, Summable (fun r => (Hilbert.tests (p i)).expand (box r) (Y i r))

theorem Image.smul (h : Image v l p Y X) (c : ℝ) :
    Image v l p (fun i => c • Y i) (c • X) := by
  obtain ⟨y,rfl,hf,hs⟩ := h
  have hh (i : I) (r : ℕ) :
      (Hilbert.tests (p i)).expand (box r) ((c • Y i) r) =
      c • (Hilbert.tests (p i)).expand (box r) (Y i r) :=
    (expand_smul (p i) (box r) c (Y i r)).symm
  refine ⟨c • y,map_smul _ _ _,(hf.const_smul c).congr ?_,?_⟩
  · filter_upwards [hs] with i hi
    unfold summed
    simp_rw [hh]
    exact (hi.hasSum.const_smul c).tsum_eq.symm
  filter_upwards [hs] with i hi
  simp_rw [hh]
  exact hi.const_smul c

theorem Image.add {Y' : I → Layers A} {X' : Axis.State v}
    (h : Image v l p Y X) (h' : Image v l p Y' X') :
    Image v l p (fun i => Y i + Y' i) (X + X') := by
  obtain ⟨y,rfl,hf,hs⟩ := h
  obtain ⟨z,rfl,hg,ht⟩ := h'
  have hh (i : I) (r : ℕ) :
      (Hilbert.tests (p i)).expand (box r) ((Y i + Y' i) r) =
      (Hilbert.tests (p i)).expand (box r) (Y i r) +
      (Hilbert.tests (p i)).expand (box r) (Y' i r) :=
    (expand_add (p i) (box r) (Y i r) (Y' i r)).symm
  refine ⟨y+z,map_add _ _ _,(hf.add hg).congr ?_,?_⟩
  · filter_upwards [hs,ht] with i hi hi'
    unfold summed
    simp_rw [hh]
    exact (hi.tsum_add hi').symm
  filter_upwards [hs,ht] with i hi hi'
  simp_rw [hh]
  exact hi.add hi'

theorem Image.zero : Image v l p (fun _ => 0) 0 := by
  refine ⟨0,map_zero _,Follows.zero.congr (.of_forall fun i => ?_),.of_forall fun i => ?_⟩
  · simp [summed,Tests.expand]
  · simp [Tests.expand]

theorem Image.sum {J : Type*} (S : Finset J)
    {Y : J → I → Layers A} {X : J → Axis.State v} (h : ∀ j ∈ S, Image v l p (Y j) (X j)) :
    Image v l p (fun i => ∑ j ∈ S, Y j i) (∑ j ∈ S, X j) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (l := l) (v := v) (p := p))
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
