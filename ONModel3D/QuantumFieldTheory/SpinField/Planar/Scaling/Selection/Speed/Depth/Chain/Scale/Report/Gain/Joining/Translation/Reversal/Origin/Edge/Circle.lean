module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
import Mathlib.Tactic.Linarith

/-! Choose a permitted period power whose hollow boundary sits immediately inside a prescribed radial cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open MeasureTheory Filter Network Network.Flow Network.Flow.Room
open Network.Volume (Space ball_volume unitVolume unitVolume_pos)
open Acceleration.Start.Local (region site site_near region_measurable)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open QFTInfra.Foundation (radius)
open scoped Classical Topology
namespace Far

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {L K r : ℝ} {X R : Finset Site} {m n : ℕ} {z : Space}


def cutoff (F : Frame κ) (T : Tuning κ) (q : Sphere) : ℝ :=
  q.2.val * F.period^T.hollow

theorem cutoff_pos (F : Frame κ) (T : Tuning κ) (q : Sphere) :
    0 < cutoff F T q :=
  mul_pos q.2.property (pow_pos F.period_pos _)

theorem circle (F : Frame κ) (T : Tuning κ) (hL : 0 < L) :
    ∃ q : Sphere, q.1 = 0 ∧ (∃ j : ℤ, q.2.val = F.period^j) ∧
      cutoff F T q ≤ L ∧ L ≤ cutoff F T q * F.period := by
  let j := F.octave L - (T.hollow:ℤ)
  let q : Sphere := (0,⟨F.period^j,zpow_pos F.period_pos j⟩)
  have he : cutoff F T q = F.period^(F.octave L) := by
    change F.period^j * F.period^T.hollow = _
    rw [← zpow_natCast,← zpow_add₀ F.period_pos.ne',show j + (T.hollow : ℤ) = F.octave L
      from sub_add_cancel _ _]
  obtain ⟨hl,hu⟩ := octave_bounds F hL
  refine ⟨q,rfl,⟨j,rfl⟩,?_⟩
  rw [he]
  exact ⟨hl,hu.le⟩

theorem norm_coordinate (z : Space) : ‖z‖ = radius (WithLp.ofLp z) := by
  have hd := Network.Volume.dist_center (WithLp.ofLp z) 0
  rw [sub_zero] at hd
  change dist z 0 = _ at hd
  rwa [dist_zero_right] at hd

theorem within (hr : 0 < r) (hn : 1 ≤ n) (hz : z ∈ region r (box n)) :
    ‖z‖ < 4 * r * n := by
  have h₁ : ‖site r z‖ ≤ (n:ℝ) := Critical.mem_box_norm.mp hz
  have h₂ := norm_sub_norm_le (WithLp.ofLp z) (r • embed (site r z))
  rw [norm_smul_of_nonneg hr.le,embed_norm] at h₂
  have h₃ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [norm_coordinate]
  linarith only [hr,mul_le_mul_of_nonneg_left h₃ hr.le, mul_le_mul_of_nonneg_left h₁ hr.le,
    h₂,site_near hr z, Current.Multiple.radius_le_norm (WithLp.ofLp z)]

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
