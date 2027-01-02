module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Booking
import Mathlib.Tactic.Linarith

/-! Return the distinguished cell for an isolated unmarked hit or an
innermost marked region, with arbitrary measurable shapes and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

variable {I : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {v w : Graph} {x : Atlas.Space} {i : I}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}
    {c : Item × Atlas.Space → I}

theorem booking_plain (s : I → Set Atlas.Space) (r : Item × Atlas.Space → ℝ)
    {a : Fin v.word.1} (hx : x ∈ d (entry v a)) (ha : (v.word.2 a).marks = 0)
    (hu : ∀ b, x ∈ d (entry v b) → (v.word.2 b).marks = 0 →
      c (entry v a) = c (entry v b)) :
    x ∈ booking s d r c v (c (entry v a)) := by
  refine reserve_winner (d := d ∘ entry v) (r := priority r ∘ entry v)
    (c := c ∘ entry v) (a := a) s ⟨hx,?_⟩
  intro b hb
  have ha' : priority r (entry v a) = 0 := ite_eq_left ha
  change priority r (entry v a) ≤ priority r (entry v b) ∧
    (priority r (entry v a) = priority r (entry v b) → c (entry v a) ≤ c (entry v b))
  by_cases h : (v.word.2 b).marks = 0
  · have he : priority r (entry v b) = 0 := ite_eq_left h
    exact ⟨ha'.trans_le he.ge,fun _ => (hu b hb h).le⟩
  have ht : 0 < priority r (entry v b) := by
    rw [priority,ite_eq_right (show (entry v b).1.marks ≠ 0 from h)]
    exact add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  exact ⟨ha'.trans_le ht.le,fun he => (ht.ne (ha'.symm.trans he)).elim⟩

theorem booking_inner (s : I → Set Atlas.Space) {a : Fin v.word.1}
    (hx : x ∈ d (entry v a))
    (hu : ∀ b, x ∈ d (entry v b) → (v.word.2 b).marks ≠ 0 ∧
      |r (entry v a)| ≤ |r (entry v b)| ∧
      (|r (entry v a)| = |r (entry v b)| → c (entry v a) ≤ c (entry v b))) :
    x ∈ booking s d r c v (c (entry v a)) := by
  refine reserve_winner (d := d ∘ entry v) (r := priority r ∘ entry v)
    (c := c ∘ entry v) (a := a) s ⟨hx,?_⟩
  intro b hb
  obtain ⟨h,h₁,h₂⟩ := hu b hb
  change priority r (entry v a) ≤ priority r (entry v b) ∧
    (priority r (entry v a) = priority r (entry v b) → c (entry v a) ≤ c (entry v b))
  rw [priority,priority,ite_eq_right (show (entry v a).1.marks ≠ 0 from (hu a hx).1),
    ite_eq_right (show (entry v b).1.marks ≠ 0 from h)]
  exact ⟨add_le_add le_rfl h₁,fun he => h₂ (add_left_cancel he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
