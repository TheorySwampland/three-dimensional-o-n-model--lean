module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Mounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price

/-! Pick the deposited graph at its full registration width and recover its exact underlying graph on every admissible location, including supports smaller than the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

open Shield.Frontier.Letter.Activation.Record.Arc
variable {T : Tuning κ} {L : Cutoff} {j : ℕ} {i : Fin G.ends.count}

local notation "X" => Surface.Chart M n
local notation "σ" => 1/(n:ℝ)

def offered (M : Model F) (n : ℕ) (G : Frame κ) (T : Tuning κ)
    (L : Cutoff) (i : Fin G.ends.count) (j : ℕ) (g : Surface.Chart M n) (y : Space) :
    Surface.Chart M n :=
  M.pick Cell.center (1/(n:ℝ)) Finset.univ
    (Registration.Patch.union g.val (image G T L (1/(n:ℝ)) i j g.val y))

theorem offered_measurable (M : Model F) (n : ℕ) (G : Frame κ) (T : Tuning κ)
    (L : Cutoff) (i : Fin G.ends.count) (j : ℕ) :
    Measurable fun z : Surface.Chart M n × Space => offered M n G T L i j z.1 z.2 :=
  (M.measurable_pick Cell.center _ _).comp (measurable_append.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      ((measurable_image G T L _ i j).comp
        ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd))))

variable (hf : Fit G) (ht : Room.Margins G T) (hp : Slot.Placement G (1/3))
    (hB : G.ratio.val = F.ratio.val) (he : G.period = F.period)
    (hD : 2*M.guard ≤ G.protect) (hn : 0 < n) (hd : 1/(n:ℝ) ≤ 1) (hL : 4 ≤ L.factor)
    (hy : ‖y‖ = 1) (w : Surface.Chart M n)
local notation "ρ" => scale G L (σ) w.val y
local notation "v₀" => shoot G T i (ρ) j y hy

include hf ht hp hB he hD hn hd hL hy

theorem admitted (hc : Clear M w.val y (ρ).val)
    (hl : dist y p.center + (ρ).val ≤ M.radius*(σ)) (hw : M.Valid Cell.center (σ) A w.val) :
    M.Valid Cell.center (σ) (insert p A) (Registration.Patch.union w.val (v₀)) := by
  have h₀ : 0 < σ := by positivity
  have hρ := ((le_mul_of_one_le_left (ρ).property.le
    (by norm_num : (1:ℝ) ≤ 4)).trans (scale_small G hL h₀ w.val y)).trans hd
  exact union_valid hw
    (shoot_valid hf ht hp hρ (scale_power ..) hy hB he hD i j hl)
    hc (shoot_inside hf ht hy hB hD)

theorem offered_value (hc : Clear M w.val y (ρ).val)
    (hl : dist y p.center + (ρ).val ≤ M.radius*(σ)) :
    (offered M n G T L i j w y).val = Registration.Patch.union w.val (v₀) := by
  have hw := admitted (i := i) (j := j) hf ht hp hB he hD hn hd hL hy w hc hl w.property
  rw [Finset.insert_eq_of_mem (Finset.mem_univ p)] at hw
  unfold offered
  rw [image_unit hy,Model.pick,dite_eq_left hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
