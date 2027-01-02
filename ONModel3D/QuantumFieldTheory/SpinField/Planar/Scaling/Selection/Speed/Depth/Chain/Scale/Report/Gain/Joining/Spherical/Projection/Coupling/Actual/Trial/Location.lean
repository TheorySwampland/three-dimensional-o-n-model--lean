module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Home
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A reserved point remains within one and a half registered radii of a
cell of the old support. The graph need only be valid there. -/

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

variable {v w u : Graph} {S T : Finset (Cell n)}
local notation "σ₀" => (1/(n:ℝ))

def Contained (M : Model F) (d : Item × Atlas.Space → Set Atlas.Space) (v : Graph) : Prop :=
  ∀ a : Fin v.word.1, ∀ z ∈ d (entry v a),
    dist z (v.point a) ≤ 3/2 * (M.guard * v.finalScale F.ratio.val a)

theorem Contained.located (hd : Contained M d v) (hv : M.Valid Cell.center σ₀ S v)
    {a : Fin v.word.1} (hx : x ∈ d (entry v a)) :
    ∃ y ∈ S, dist x y.center ≤ 3/2 * (M.radius * σ₀) := by
  obtain ⟨y,hy,he⟩ := hv.2.2.2.2 a
  refine ⟨y,hy,(dist_triangle x (v.point a) y.center).trans ?_⟩
  linarith only [he,hd a x hx,dist_nonneg (x := v.point a) (y := y.center)]

theorem Contained.within (hd : Contained M d v) (hv : M.Valid Cell.center σ₀ S v)
    {a : Fin v.word.1} (hx : x ∈ d (entry v a)) :
    dist x (v.point a) ≤ 3/2 * (M.radius * σ₀) := by
  obtain ⟨y,_,he⟩ := hv.2.2.2.2 a
  linarith only [he,hd a x hx,dist_nonneg (x := v.point a) (y := y.center)]

theorem booking_near (hn : 0 < n)
    (hd : Contained M d v) (hv : M.Valid Cell.center σ₀ S v)
    (hx : x ∈ booking piece d r (home hn) v i) :
    dist x (Atlas.number n i).center ≤ 2*σ₀ + 3/2*(M.radius * σ₀) := by
  by_cases he : ∃ a, x ∈ d (entry v a)
  · obtain ⟨a,hc,ha,_⟩ := booking_witness hx he
    rw [← hc]
    refine (dist_triangle x (v.point a) _).trans ?_
    rw [add_comm (2*σ₀)]
    exact add_le_add (hd.within hv ha) (home_near hn (entry v a))
  have hz := piece_bound hn ((booking_fallback (not_exists.mp he)).mp hx)
  exact hz.trans (le_add_of_nonneg_right (by have := M.radius_pos; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
