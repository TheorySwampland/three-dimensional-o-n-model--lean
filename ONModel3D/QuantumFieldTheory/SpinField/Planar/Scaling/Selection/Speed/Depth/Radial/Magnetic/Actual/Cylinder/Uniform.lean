module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Bound
import Mathlib.Tactic.Positivity

/-! The two component estimates are preserved by finite linear
combinations. The moment for the row is chosen before testing the field. -/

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


def Uniform (l : Filter I) (p p' : I → Letters A) (P : ∀ i, Pair A (s i)) : Prop :=
  ∃ k a : ℕ, 2 ≤ k ∧ ∀ b : ℕ, 1 ≤ b → ∃ d > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i in l, Update.Power.Bound (p i) (p' i) b k a d C (P i)

omit [Nonempty A] in
theorem Uniform.smul (h : Uniform l p p' P) (c : ℝ) :
    Uniform l p p' (fun i => c • P i) := by
  obtain ⟨k,a,hk,h⟩ := h
  refine ⟨k,a,hk,fun b hb => ?_⟩
  obtain ⟨d,hd,C,hC,h₁⟩ := h b hb
  exact ⟨d,hd,|c| * C+1,by positivity,h₁.mono fun i hi =>
    (hi.scale c).mono le_rfl le_rfl le_rfl le_rfl (le_add_of_nonneg_right zero_le_one)⟩

omit [Nonempty A] in
theorem Uniform.add (h : Uniform l p p' P) (h' : Uniform l p p' P') :
    Uniform l p p' (fun i => P i + P' i) := by
  obtain ⟨k,a,hk,h⟩ := h
  obtain ⟨k',a',_,h'⟩ := h'
  refine ⟨max k k',max a a',hk.trans (le_max_left _ _),fun b hb => ?_⟩
  obtain ⟨d,hd,C,hC,h₁⟩ := h b hb
  obtain ⟨d',hd',C',hC',h₂⟩ := h' b hb
  refine ⟨min d d',lt_min hd hd',C+C',add_pos hC hC',?_⟩
  filter_upwards [h₁,h₂] with i hi hi'
  exact (hi.mono le_rfl (le_max_left _ _) (le_max_left _ _) (min_le_left _ _) le_rfl).add
    (hi'.mono le_rfl (le_max_right _ _) (le_max_right _ _) (min_le_right _ _) le_rfl) hb

omit [Nonempty A] in
theorem Uniform.zero : Uniform l p p' (s := s) (fun _ => 0) := by
  refine ⟨2,0,le_rfl,fun b hb => ⟨1,one_pos,1,one_pos,.of_forall fun i => ?_⟩⟩
  have hh : Update.Power.Bound (p i) (p' i) b 2 0 1 0 (0 : Pair A (s i)) := by
    simpa only [sum_empty] using Update.Power.Bound.sum
      (S := (∅ : Finset Unit)) (V := fun _ => (0 : Pair A (s i))) (B := fun _ => (0:ℝ))
      (q := p i) (z := p' i) (k := 2) (a := 0) (δ := 1)
      (fun j hj => (notMem_empty j hj).elim) hb
  exact hh.mono le_rfl le_rfl le_rfl le_rfl zero_le_one

omit [Nonempty A] in
theorem Uniform.sum {J : Type} (S : Finset J)
    {P : J → ∀ i, Pair A (s i)} (h : ∀ j ∈ S, Uniform l p p' (P j)) :
    Uniform l p p' (fun i => ∑ j ∈ S, P j i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (l := l) (s := s) (p := p) (p' := p'))
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
