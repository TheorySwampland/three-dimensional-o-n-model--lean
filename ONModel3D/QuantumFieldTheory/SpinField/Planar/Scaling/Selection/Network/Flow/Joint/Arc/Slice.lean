module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Stair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace

/-! Read the two components of a representative at a wider
slice. The widening weight cancels the exact change of load. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Letter.Period.Magnetic.Germ
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable {κ τ ι : Type} {F : Frame κ} {H : Frame τ} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {X Y : Family → MvPowerSeries ι ℝ}
    {x : (ι → ℝ) → Space F H} {u v : ℝ}
    (ht : ∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X u) (scaled H Y u) i))

include ht in
theorem components :
    (∀ i, sample Z M (fun z => (left ∘ x) z i) = reduce Z M (scaled F X u i)) ∧
    (∀ j, sample Z M (fun z => (right ∘ x) z j) = reduce Z M (scaled H Y u j)) := by
  constructor
  · intro i
    simp only [Function.comp_apply,left_apply]
    exact ht (.inl i)
  intro j
  simp only [Function.comp_apply,right_apply]
  exact ht (.inr j)

theorem larger {y : (ι → ℝ) → Table.Map F.Tone} (hy : AnalyticAt ℝ y 0) (hu : u ≤ v)
    (hh : ∀ i, sample Z M (fun z => y z i) = reduce Z M (scaled F X u i)) (i : F.Tone) :
    sample Z M (fun z => (F.widen u v ∘ y) z i) = reduce Z M (scaled F X v i) := by
  let c := Real.exp (-(v-u) * F.size i)
  have ha : AnalyticAt ℝ (fun z => y z i) 0 := ((Table.eval i).analyticAt _).comp hy
  have he := (Mark.Trace.jet Z M).const_mul c ha
  simp only [Function.comp_apply,Frame.widen,Table.relax_apply_of_le _ _ _ hu]
  refine he.trans ?_
  refine (Algebra.smul_def c (sample Z M (fun z => y z i))).symm.trans ?_
  exact (congrArg (c • ·) (hh i)).trans (reduce_widen Z M i)

include ht in
theorem both_larger (hx : AnalyticAt ℝ x 0) (hu : u ≤ v) :
    let y := widen F H u v ∘ x
    (∀ i, sample Z M (fun z => (left ∘ y) z i) = reduce Z M (scaled F X v i)) ∧
    (∀ j, sample Z M (fun z => (right ∘ y) z j) = reduce Z M (scaled H Y v j)) := by
  intro y
  obtain ⟨hl,hr⟩ := components ht
  constructor
  · intro i
    simp only [y,Function.comp_apply,left_widen]
    exact larger ((left.analyticAt _).comp hx) hu hl i
  intro j
  simp only [y,Function.comp_apply,right_widen]
  exact larger ((right.analyticAt _).comp hx) hu hr j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
