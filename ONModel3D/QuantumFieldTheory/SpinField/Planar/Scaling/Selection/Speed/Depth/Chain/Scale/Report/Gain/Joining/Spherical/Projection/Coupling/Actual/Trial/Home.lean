module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Booking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Use the actual midpoint division to locate every original leg. The
cell is a measurable function of the item and its native chart. -/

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
    {n : ℕ} {i : Fin (Atlas.count n)} {x : Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}

def native (a : Item × Atlas.Space) : Atlas.Space := Atlas.chart a.2 a.1.center

theorem measurable_native : Measurable native := by
  have hz : Measurable (fun a : Item × Atlas.Space => a.2) := measurable_snd
  have hu : Measurable (fun a : Item × Atlas.Space => a.1.center) :=
    Item.measurable_center.comp measurable_fst
  unfold native
  simpa only [Function.comp_def] using Atlas.measurable_chart.comp (hz.prodMk hu)

theorem native_entry (v : Graph) (a : Fin v.word.1) : native (entry v a) = v.point a := rfl

variable (hn : 0 < n)

def home (hn : 0 < n) (a : Item × Atlas.Space) :=
  ((piece_division hn).cover (native a) (Atlas.chart_norm _ _)).choose

theorem home_mem (a : Item × Atlas.Space) : native a ∈ piece (home hn a) :=
  ((piece_division hn).cover (native a) (Atlas.chart_norm _ _)).choose_spec

theorem home_eq {a : Item × Atlas.Space} : home hn a = i ↔ native a ∈ piece i := by
  constructor
  · rintro rfl
    exact home_mem hn a
  intro h
  by_contra he
  exact Set.disjoint_left.mp (piece_disjoint he) (home_mem hn a) h

theorem measurable_home : Measurable (home hn) := by
  intro s _
  have he : home hn ⁻¹' s =
      ⋃ i : Fin (Atlas.count n), ⋃ _ : i ∈ s, native ⁻¹' piece i := by
    ext a
    simp only [Set.mem_preimage,Set.mem_iUnion,← home_eq hn]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨i,hi,he⟩ => he.symm ▸ hi⟩
  rw [he]
  exact .iUnion fun j => .iUnion fun _ => (piece_measurable j).preimage measurable_native

include hn in
theorem piece_bound (hx : x ∈ piece i) :
    dist x (Atlas.number n i).center ≤ 2 * (1/(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine (piece_near hx).trans_eq ?_
  rw [Atlas.gap]
  field_simp
  norm_num

theorem home_near (a : Item × Atlas.Space) :
    dist (native a) (Atlas.number n (home hn a)).center ≤ 2 * (1/(n:ℝ)) :=
  piece_bound hn (home_mem hn a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
