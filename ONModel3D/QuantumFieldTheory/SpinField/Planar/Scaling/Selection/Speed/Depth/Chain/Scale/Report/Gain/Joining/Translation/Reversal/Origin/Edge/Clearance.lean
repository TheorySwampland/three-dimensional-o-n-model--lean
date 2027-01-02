module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Circle
import Mathlib.Tactic.Linarith

/-! A circle enclosing the fixed cells leaves a uniform lower bound for the distance of any exterior insertion. -/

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


theorem clearance (T : Tuning κ) {q : Sphere} {w : Family}
    (hf : 2 ≤ F.protect) (hq : q.1 = 0) (hw : Enclosure F w q)
    (ht : q.2.val * F.period^T.hollow ≤ ‖z‖) (hne : w.1 ≠ 0) :
    ‖z‖/2 ≤ Network.Flow.clearance w (WithLp.ofLp z) := by
  have hp : 0 < F.protect := by linarith only [hf]
  refine clearance_ge hne fun i => le_max_of_le_left ?_
  have hh := hw.inside i
  rw [Inside,hq,sub_zero] at hh
  have hl := (div_le_div_of_nonneg_left q.2.property.le (by norm_num) hf)
  have hl' := le_mul_of_one_le_right q.2.property.le (one_le_pow₀ (n := T.hollow) F.period_gt.le)
  have he := dist_triangle (Volume.center (WithLp.ofLp z)) (Volume.center (w.2 i).center)
    (Volume.center 0)
  rw [Volume.dist_center,Volume.dist_center,Volume.dist_center,sub_zero,sub_zero,
    ← norm_coordinate] at he
  linarith only [hh,hl,hl',ht,he,mul_pos hp ((w.2 i).last_pos F.ratio_ge)]

theorem encloses {q : Sphere} (hF : 0 < F.protect)
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.protect = F.protect)
    (hr : 0 < r) (hR : R ⊆ box m) (hq : q.1 = 0) (hpow : ∃ j : ℤ, q.2.val = F.period^j)
    (hsize : 2 * (r * m + r/2) * F.protect ≤ q.2.val)
    (w : Fiber G (r/2) r R) : Enclosure F w.val q := by
  have hd : G.ratio.val = F.ratio.val := by
    change G.period^G.long = F.period^F.long
    rw [hp,hl]
  have hw := w.property
  rw [Carrier,he,hd] at hw
  refine ⟨⟨hw.1,?_⟩,hpow,?_⟩
  · simpa only [Frame.Tuned,Frame.octave,hp] using hw.2.1
  intro i
  obtain ⟨x,hx,hi⟩ := hw.2.2 i
  have hi' := norm_sub_norm_le (w.val.2 i).center (r • embed x)
  rw [norm_smul_of_nonneg hr.le,embed_norm] at hi'
  have hx' : ‖x‖ ≤ (m:ℝ) := Critical.mem_box_norm.mp (hR hx)
  rw [Inside,hq,sub_zero]
  refine lt_of_lt_of_le ?_ ((le_div_iff₀ hF).mpr hsize)
  linarith only [hi,hi',mul_le_mul_of_nonneg_left hx' hr.le,
    Current.Multiple.radius_le_norm (w.val.2 i).center,
    mul_pos hF ((w.val.2 i).last_pos F.ratio_ge)]

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
