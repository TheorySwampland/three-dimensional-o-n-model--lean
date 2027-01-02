module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same contact distance as in the seed program keeps the hard
booking of the first graph unchanged by a separated graph. -/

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

theorem booking_contact (hn : 0 < n) (hm : 2 ≤ M.radius) {ha : 0 ≤ 3*M.radius}
    (h : inventory v = inventory w + inventory u)
    (hw : M.Valid Cell.center σ₀ S w) (hu : M.Valid Cell.center σ₀ T u)
    (hd : Contained M d w) (he : Contained M d u)
    (hf : (Pressure.Geometry.contact n (3*M.radius) ha).Apart (insert (Atlas.number n i) S) T) :
    booking piece d r (home hn) v i = booking piece d r (home hn) w i := by
  have hr : 2*σ₀ ≤ M.radius*σ₀ :=
    mul_le_mul_of_nonneg_right hm (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have sep (x : Cell n) (hx : x ∈ insert (Atlas.number n i) S) (y : Cell n) (hy : y ∈ T) :
      3*(M.radius*σ₀) < dist x.center y.center := by
    rw [show 3*(M.radius*σ₀) = 3*M.radius/(n:ℝ) by ring]
    exact lt_of_not_ge (hf x hx y hy)
  have hp := sep (Atlas.number n i) (mem_insert_self ..)
  refine booking_separate h ?_ ?_ ?_
  · intro b hb
    have h₀ := home_near hn (entry u b)
    rw [hb,native_entry] at h₀
    obtain ⟨y,hy,h₁⟩ := M.location (p := Cell.center) (s := σ₀) (S := T) ⟨u,hu⟩ b
    linarith only [hp y hy,h₀,h₁,hr,dist_triangle (Atlas.number n i).center (u.point b)
      y.center,dist_comm (u.point b) (Atlas.number n i).center,
      show 0 ≤ (1/(n:ℝ)) by positivity]
  · intro b
    refine Set.disjoint_left.mpr ?_
    intro z hz hi
    obtain ⟨y,hy,ht⟩ := he.located hu hz
    have h₀ := piece_bound hn hi
    linarith only [hp y hy,h₀,hr,ht,dist_triangle (Atlas.number n i).center z y.center,
      dist_comm z (Atlas.number n i).center,show 0 ≤ (1/(n:ℝ)) by positivity]
  intro a b _
  refine Set.disjoint_left.mpr ?_
  intro z hz ht
  obtain ⟨x,hx,h₀⟩ := hd.located hw ht
  obtain ⟨y,hy,h₁⟩ := he.located hu hz
  linarith only [sep x (mem_insert_of_mem hx) y hy,h₀,h₁,
    dist_triangle x.center z y.center,dist_comm z x.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
