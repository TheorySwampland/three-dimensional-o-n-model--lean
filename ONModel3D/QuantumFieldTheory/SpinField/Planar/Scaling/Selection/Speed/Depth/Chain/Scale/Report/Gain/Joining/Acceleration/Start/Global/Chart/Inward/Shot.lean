module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Single
import Mathlib.Tactic.Linarith

/-! Realize the inward template in the chart centered at the inserted point. The aligned period lattice and the old spherical guard are both preserved. -/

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

open Network.Flow.Room
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (protected_chart)
variable {T : Tuning κ} {ρ : Spacing} {j : ℕ} {i : Fin G.ends.count}
    (hf : Fit G) (ht : Margins G T) (hp : Slot.Placement G (1/3))
    (hρ : ρ.val ≤ 1) (hu : ∃ a : ℤ, ρ.val = G.period^a)
    (hy : ‖y‖ = 1)
local notation "k₀" => Start.Contact.segment G T (Sum.inr i) (0,ρ) j
local notation "z₀" => Subtype.val (Prod.snd (bottom G.ratio (0,ρ) j))

def shoot (G : Frame κ) (T : Tuning κ) (i : Fin G.ends.count) (ρ : Spacing)
    (j : ℕ) (y : Space) (hy : ‖y‖ = 1) : Graph :=
  Graph.single y hy (Start.Contact.segment G T (.inr i) (0,ρ) j)

theorem shoot_eq :
    shoot G T i ρ j y hy = Graph.single y hy (Transfer.shoot G i (0,ρ) j) := by
  rw [Transfer.shoot_eq G T]
  rfl

include hf hp hu in
theorem shoot_proper : Proper G (k₀) := by
  have ha := Slot.valid_arm hf (by norm_num : (1:ℝ)/3 < 1/2) (hp.localWord i) le_rfl j
  obtain ⟨a,ha'⟩ := hu
  rw [← Transfer.shoot_eq,Transfer.shoot,← place_arm]
  exact ⟨Letter.Period.Magnetic.Placement.legal_place _ _ ha.1,Letter.Period.Magnetic.Placement.tuned_place _ _ ha' ha.2.1⟩

include hf ht

theorem planar (l : Fin (k₀).1) :
    QFTInfra.Foundation.radius ((k₀).2 l).center + G.protect*((k₀).2 l).last G.ratio.val < ρ.val := by
  have h := Start.Contact.segment_local ht hf (.inr i) (0,ρ) j l
  simpa only [LocalAt,sub_zero] using h

include hρ in
theorem centered (l : Fin (k₀).1) : QFTInfra.Foundation.radius ((k₀).2 l).center ≤ 2 := by
  have hh := mul_pos hf.pos (((k₀).2 l).last_pos G.ratio_ge)
  linarith only [planar hf ht l,hρ,hh]

theorem shoot_inside (hB : G.ratio.val = F.ratio.val) (hd : 2*M.guard ≤ G.protect) :
    Inside M (shoot G T i ρ j y hy) y ρ.val := by
  intro l
  change dist (Atlas.chart y ((k₀).2 l).center) y +
    M.guard*(Atlas.unit ((k₀).2 l).center * ((k₀).2 l).last F.ratio.val) ≤ ρ.val
  have h₁ := Atlas.chart_short y ((k₀).2 l).center 0
  rw [Atlas.chart_zero hy,sub_zero] at h₁
  rw [← hB]
  refine le_trans (add_le_add h₁ ?_) (planar hf ht l).le
  refine mul_le_mul (by linarith only [hd,M.guard_pos]) ?_
    (mul_pos (Atlas.unit_pos _) (((k₀).2 l).last_pos G.ratio_ge)).le hf.pos.le
  exact mul_le_of_le_one_left (((k₀).2 l).last_pos G.ratio_ge).le (Atlas.unit_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
