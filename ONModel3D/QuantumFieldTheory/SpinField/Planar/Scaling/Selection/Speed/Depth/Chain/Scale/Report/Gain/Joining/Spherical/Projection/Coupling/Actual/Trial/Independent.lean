module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Detached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Apart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Test each exterior leg separately against a legal support for the
local graph. Each of those tests preserves the same measurable division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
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

local notation "R₀" => (M.radius*σ₀)
variable {p : Cell n}
set_option maxHeartbeats 1600000

theorem booking_detached (hn : 0 < n) (hm : 2 ≤ M.radius)
    (h : inventory v = inventory w + inventory u) (hu : M.Valid Cell.center σ₀ T u)
    (hd : Contained M d w) (he : Contained M d u)
    (hf : Detached M (Atlas.number n i) w u) :
    booking piece d r (home hn) v i = booking piece d r (home hn) w i := by
  have hr : 2*σ₀ ≤ R₀ :=
    mul_le_mul_of_nonneg_right hm (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hh : 0 ≤ σ₀ := by positivity
  refine booking_separate h ?_ ?_ ?_
  · intro b hb
    have h₀ := home_near hn (entry u b)
    rw [hb,native_entry] at h₀
    have hb' := mul_nonneg (zero_le_one.trans M.guard_pos) (u.final_pos F.ratio_ge b).le
    linarith only [hf.bound b,h₀,hr,hh,hb',dist_comm (u.point b) (Atlas.number n i).center]
  · intro b
    refine Set.disjoint_left.mpr ?_
    intro z hz hi
    linarith only [hf.bound b,piece_bound hn hi,hr,hh,he b z hz,Mixed.Pocket.radius_bound hu b,
      dist_triangle (Atlas.number n i).center z (u.point b),dist_comm z (Atlas.number n i).center]
  intro a b _
  refine Set.disjoint_left.mpr ?_
  intro z hz ht
  obtain ⟨x,hx,h₀⟩ := hd.located (a := a) (hf b).2 ht
  linarith only [mem_abroad.mp hx,h₀,he b z hz,Mixed.Pocket.radius_bound hu b,
    dist_triangle x.center z (u.point b),dist_comm z x.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
