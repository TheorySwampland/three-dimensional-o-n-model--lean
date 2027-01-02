module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Leading

/-! Keep the prescribed pole whenever it is safe. Otherwise use only the
unique largest obstruction. The resulting choice is measurable in the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical
open Spherical.Atlas (Space)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Graph
open MeasureTheory Finset
open scoped Classical

variable {D B R : ℝ} {z : Space} {g u : Graph}
    {i j : Fin g.word.1}


def seek (D B : ℝ) (z : Space) (k : ℕ) (g : Graph) : Prop :=
  g.Clearance (D/2) B z ∨ ∃ i : Fin g.word.1, i.val = k ∧ Leading D B z g i

theorem exists_seek (D B : ℝ) (z : Space) (g : Graph) : ∃ k, seek D B z k g := by
  by_cases h : g.Clearance (D/2) B z
  · exact ⟨0,Or.inl h⟩
  obtain ⟨i,hi⟩ := exists_leading h
  exact ⟨i.val,Or.inr ⟨i,rfl,hi⟩⟩

theorem measurable_seek (D B : ℝ) (z : Space) (k : ℕ) :
    MeasurableSet {g : Graph | seek D B z k g} := by
  unfold seek
  rw [Set.ofPred_or]
  refine (measurable_clearance measurable_const _ _).union (measurable_pred fun n => ?_)
  have hb (i : Fin n) : MeasurableSet {x : Input n | Blocked D B z (assemble n x) i} :=
    measurableSet_lt ((measurable_point i).dist measurable_const)
      ((measurable_final B i).const_mul _)
  have hh (i : Fin n) : MeasurableSet {x : Input n | Leading D B z (assemble n x) i} := by
    change MeasurableSet {x : Input n | Blocked D B z (assemble n x) i ∧
      ∀ j : Fin n, Blocked D B z (assemble n x) j →
        (assemble n x).finalScale B j ≤ (assemble n x).finalScale B i}
    simp only [imp_iff_not_or,Set.ofPred_and,Set.ofPred_or,Set.ofPred_forall]
    exact (hb i).inter (.iInter fun j => (hb j).compl.union
      (measurableSet_le (measurable_final B j) (measurable_final B i)))
  change MeasurableSet {x : Input n | ∃ i : Fin n, i.val = k ∧ Leading D B z (assemble n x) i}
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun i => (MeasurableSet.const _).inter (hh i)

def axis (D B : ℝ) (z : Space) (g : Graph) :=
  if g.Clearance (D/2) B z then z else candidate D B (Nat.find (exists_seek D B z g)) g

theorem measurable_axis (D B : ℝ) (z : Space) : Measurable (axis D B z) :=
  Measurable.ite (measurable_clearance measurable_const _ _) measurable_const
    (Measurable.find (measurable_candidate D B) (measurable_seek D B z) (exists_seek D B z))

theorem axis_norm (D B : ℝ) (hz : ‖z‖ = 1) (g : Graph) : ‖axis D B z g‖ = 1 := by
  unfold axis
  split
  · exact hz
  exact candidate_norm ..

theorem axis_of_clear (h : g.Clearance (D/2) B z) : axis D B z g = z :=
  ite_eq_left h

theorem axis_of_blocked (h : ¬g.Clearance (D/2) B z) :
    ∃ i, Leading D B z g i ∧ axis D B z g = candidate D B i.val g := by
  obtain ⟨i,hi,hp⟩ := (Nat.find_spec (exists_seek D B z g)).resolve_left h
  exact ⟨i,hp,by rw [axis,ite_eq_right h,hi]⟩

theorem axis_clear (hD : 2 ≤ D) (hB : 1 ≤ B) (hp : g.Protected D B)
    (hs : ∀ i, D*g.finalScale B i ≤ 1) : g.Clearance (D/2) B (axis D B z g) := by
  by_cases h : g.Clearance (D/2) B z
  · rwa [axis_of_clear h]
  obtain ⟨i,hi,he⟩ := axis_of_blocked h
  rw [he]
  exact hi.clear hD hB hp hs

theorem axis_near (hD : 2 ≤ D) (hB : 1 ≤ B) (hr : 0 ≤ R) (hs : R ≤ 1)
    (hg : ∀ i, D*g.finalScale B i ≤ R) : dist (axis D B z g) z ≤ 3/2 * R := by
  by_cases h : g.Clearance (D/2) B z
  · rw [axis_of_clear h,dist_self]
    exact mul_nonneg (by norm_num) hr
  obtain ⟨i,hi,he⟩ := axis_of_blocked h
  rw [he]
  exact (hi.near hD hB (fun j => (hg j).trans hs)).trans
    (mul_le_mul_of_nonneg_left (hg i) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
