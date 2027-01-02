module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Observable

/-! Check measurability of a graph and an auxiliary variable on each
fixed word length. There is no choice of an ordering across lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open MeasureTheory Filter
open scoped Topology Classical


open Spherical.Mixed (Graph)

variable {n : ℕ} {Z : Type} [MeasurableSpace Z]

private def view (a : Graph.Input n) (v : Graph) : Graph.Input n :=
  if h : v.word.1 = n then h ▸ (show Graph.Input v.word.1 from (Graph.code v).2) else a

private theorem view_assemble (a b : Graph.Input n) : view a (Graph.assemble n b) = b := by
  unfold view
  exact dite_eq_left (show (Graph.assemble n b).word.1 = n from rfl)

private theorem measurable_view (a : Graph.Input n) : Measurable (view a) := by
  apply Graph.measurable
  intro m
  by_cases h : m = n
  · subst m
    rw [show view a ∘ Graph.assemble n = id from funext fun b => view_assemble a b]
    exact measurable_id
  have he : view a ∘ Graph.assemble m = fun _ => a := by
    funext b
    exact dite_eq_right (show (Graph.assemble m b).word.1 ≠ n from h)
  rw [he]
  exact measurable_const

private theorem exists_word (v : Graph) (h : v.word.1 = n) :
    ∃ a : Graph.Input n, Graph.assemble n a = v := by
  subst n
  exact ⟨(Graph.code v).2,Graph.code.symm_apply_apply v⟩

theorem graph_pred {P : Graph → Z → Prop}
    (h : ∀ m, MeasurableSet {z : Graph.Input m × Z | P (Graph.assemble m z.1) z.2}) :
    MeasurableSet {z : Graph × Z | P z.1 z.2} := by
  have hn : Measurable (fun v : Graph => v.word.1) :=
    Graph.measurable fun m => (measurable_const (a := m))
  let D (m : ℕ) := {z : Graph × Z | z.1.word.1 = m ∧ P z.1 z.2}
  have hd (m : ℕ) : MeasurableSet (D m) := by
    by_cases hm : Nonempty (Graph.Input m)
    · obtain ⟨a⟩ := hm
      have he (v : Graph) (hv : v.word.1 = m) : Graph.assemble m (view a v) = v := by
        obtain ⟨b,rfl⟩ := exists_word v hv
        rw [view_assemble]
      have hs : D m = {z : Graph × Z | z.1.word.1 = m} ∩
          {z : Graph × Z | P (Graph.assemble m (view a z.1)) z.2} := by
        ext z
        change (z.1.word.1 = m ∧ P z.1 z.2) ↔
          (z.1.word.1 = m ∧ P (Graph.assemble m (view a z.1)) z.2)
        exact and_congr_right fun hz => by rw [he _ hz]
      rw [hs]
      exact ((measurableSet_singleton m).preimage (hn.comp measurable_fst)).inter
        ((h m).preimage (((measurable_view a).comp measurable_fst).prodMk measurable_snd))
    have he : D m = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      hm ⟨(exists_word z.1 hz.1).choose⟩
    rw [he]
    exact MeasurableSet.empty
  rw [show {z : Graph × Z | P z.1 z.2} = ⋃ m, D m by ext; simp [D]]
  exact .iUnion hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
