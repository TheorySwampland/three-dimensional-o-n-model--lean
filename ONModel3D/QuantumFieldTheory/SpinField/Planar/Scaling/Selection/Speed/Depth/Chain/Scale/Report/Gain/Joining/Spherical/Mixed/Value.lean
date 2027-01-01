module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Output

/-! The scalar is Borel jointly in the graph and the common chart.
No legality or noncollision restriction on the input label is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open QFTInfra.Foundation (radius)
open MeasureTheory

namespace Borel

variable {K : Kernel 2} {δ : ℝ} {X : Type} [MeasurableSpace X]
    {κ : Type} [Fintype κ] {s : Diagram.Shape}

abbrev Slice (n : ℕ) := (Fin n → Item) × Graph.Poles n

private def empty_slice (n : ℕ) : Slice n :=
  (fun _ => .inl (0,⟨1,one_pos⟩,0),⟨fun _ => Atlas.north,fun _ => Atlas.north_norm⟩)

private def pick_slice (n : ℕ) (g : Graph) : Slice n :=
  if h : g.word.1 = n then h ▸ (Graph.code g).2 else empty_slice n

private theorem pick_at (n : ℕ) (u : Slice n) : pick_slice n (Graph.assemble n u) = u := by
  rw [pick_slice,dite_eq_left (show (Graph.assemble n u).word.1 = n from rfl)]
  rfl

private theorem pick_borel (n : ℕ) : Measurable (pick_slice n) := by
  refine Graph.measurable fun k => ?_
  by_cases h : k = n
  · subst k
    rw [show pick_slice n ∘ Graph.assemble n = id from funext (pick_at n)]
    exact measurable_id
  have he : pick_slice n ∘ Graph.assemble k = fun _ => empty_slice n := by
    funext x
    rw [Function.comp_apply,pick_slice,dite_eq_right (show (Graph.assemble k x).word.1 ≠ n from h)]
  rw [he]
  exact measurable_const

set_option maxHeartbeats 1600000 in
theorem actual (h : (magneticExtension K).IsConformal (fun _ => δ))
    (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (F : Frame κ)
    {z : X → Atlas.Space} {g : X → Graph} (hz : Measurable z) (hg : Measurable g) :
    Measurable (fun x => (g x).value (z x) b (Grade.law K δ) D F) := by
  have he : Measurable fun q : ℕ × X =>
      (Graph.assemble q.1 (pick_slice q.1 (g q.2))).value (z q.2) b (Grade.law K δ) D F := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hs := (pick_borel n).comp hg
    exact output b D F (n := n) (x := fun x => (pick_slice n (g x)).1) (z := fun x => (pick_slice n (g x)).2.val) h hs.fst (measurable_subtypeVal.comp hs.snd)
      hz (fun x => (pick_slice n (g x)).2.property)
  have hr (u : Graph) : Graph.assemble u.word.1 (pick_slice u.word.1 u) = u := by
    rw [pick_slice,dite_eq_left rfl]
    rfl
  have hn := he.comp ((measurable_length.comp (Graph.measurable_word.comp hg)).prodMk measurable_id)
  change Measurable (fun x => (Graph.assemble (g x).word.1
    (pick_slice (g x).word.1 (g x))).value (z x) b (Grade.law K δ) D F) at hn
  simp_rw [hr] at hn
  exact hn

end Borel

variable {κ : Type} [Fintype κ] {F : Frame κ}
    {o : F.Tables} {t : Grade.Gain F o} {b : Book κ}
    {η : Wide} {A C Δ : ℝ}

theorem Graph.measurable_value (p : Grade.Sample t b η C A Δ) :
    Measurable (fun q : Atlas.Space × Graph => q.2.value q.1 b p.L p.D F) :=
  Borel.actual p.data.conformal b p.D F measurable_fst measurable_snd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
