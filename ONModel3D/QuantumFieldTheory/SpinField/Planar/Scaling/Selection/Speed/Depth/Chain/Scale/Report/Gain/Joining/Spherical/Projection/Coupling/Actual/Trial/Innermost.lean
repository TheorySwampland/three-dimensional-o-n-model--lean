module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Retained
import Mathlib.Tactic.Linarith

/-! With native final scales, the selected region is enclosed in every
other hit. The order of equally sized words cannot affect the result. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

open Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {v : Graph} {a b : Fin v.word.1} {x : Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {D B : ℝ}


variable {I : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {c : Item × Atlas.Space → I}

theorem enclosing_priority (hD : 1 ≤ D) (hB : 1 ≤ B) (h : v.Enclosed D B a b) :
    priority (reach B) (entry v a) < priority (reach B) (entry v b) := by
  obtain ⟨hn,hf⟩ := enclosed_outer hD hB h
  have ha := Graph.final_pos (g := v) hB a
  have hb := Graph.final_pos (g := v) hB b
  rw [priority,priority,ite_eq_right (show (entry v b).1.marks ≠ 0 from hn),
    reach_entry,reach_entry,abs_of_pos ha,abs_of_pos hb]
  split
  · linarith only [hb]
  exact add_lt_add_right hf _

theorem Sheltered.innermost (hd : Sheltered D B d v) (hp : v.Protected D B)
    (hD : 1 ≤ D) (hB : 1 ≤ B)
    (ha : Winner (d ∘ entry v) (priority (reach B) ∘ entry v) (c ∘ entry v) a x)
    (hb : x ∈ d (entry v b)) (hne : a ≠ b) : v.Enclosed D B a b := by
  rcases hd.nested hp ha.1 hb hne with h|h
  · exact h
  exact (not_le.mpr (enclosing_priority hD hB h) (ha.2 b hb).1).elim

theorem Sheltered.unique (hd : Sheltered D B d v) (hp : v.Protected D B)
    (hD : 1 ≤ D) (hB : 1 ≤ B)
    (ha : Winner (d ∘ entry v) (priority (reach B) ∘ entry v) (c ∘ entry v) a x)
    (hb : Winner (d ∘ entry v) (priority (reach B) ∘ entry v) (c ∘ entry v) b x) :
    a = b := by
  by_contra h
  exact not_le.mpr (enclosing_priority hD hB (hd.innermost hp hD hB ha hb.1 h)) (hb.2 a ha.1).1

theorem Sheltered.plain (hd : Sheltered D B d v) (hp : v.Protected D B)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (s : I → Set Atlas.Space)
    (r : Item × Atlas.Space → ℝ) (c : Item × Atlas.Space → I)
    (ha : (v.word.2 a).marks = 0) : d (entry v a) ⊆ booking s d r c v (c (entry v a)) := by
  intro x hx
  exact booking_plain s r hx ha fun b hb h =>
    congrArg (c ∘ entry v) (hd.unique_plain hp hD hB hx hb ha h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
