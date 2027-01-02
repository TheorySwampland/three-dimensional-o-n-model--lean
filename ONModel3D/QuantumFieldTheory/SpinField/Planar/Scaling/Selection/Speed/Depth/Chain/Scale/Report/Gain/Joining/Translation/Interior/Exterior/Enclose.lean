module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Gap
import Mathlib.Tactic.Linarith

/-! Choose one allowed enclosing sphere for an entire fixed support including all its diagrams. This choice concerns only the occupied cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume)
open Acceleration.Support (Carrier Fiber omega_cover)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide}

set_option maxHeartbeats 950000

open Shield.Frontier.Letter.Activation.Record.Arc (extent)

theorem ratios (hp : G.period = F.period) (hl : G.long = F.long) :
    G.ratio.val = F.ratio.val := by
  change G.period^G.long = F.period^F.long
  rw [hp,hl]

theorem enclosure_at (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hu : u ≤ 1) (hq : q.1 = 0)
    (ho : ∃ m : ℤ, q.2.val = F.period^m)
    (hd : Shield.Frontier.Letter.Activation.Record.Arc.extent r X * F.protect ≤ q.2.val)
    (w : Fiber G u r X) : Enclosure F w.val q := by
  have hw := w.property
  rw [Carrier,he,ratios hp hl] at hw
  refine ⟨⟨hw.1,?_⟩,ho,?_⟩
  · simpa only [Frame.Tuned,Frame.octave,hp] using hw.2.1
  intro i
  obtain ⟨x,hx,hi⟩ := hw.2.2 i
  have hp₀ : 0 < F.protect := zero_lt_two.trans_le hf
  have hh := single_le_sum (fun a _ => norm_nonneg (r • embed a)) hx
  rw [Inside,hq,sub_zero]
  refine lt_of_lt_of_le ?_ ((le_div_iff₀ hp₀).mpr hd)
  unfold Shield.Frontier.Letter.Activation.Record.Arc.extent
  linarith only [hi,hu,hh,norm_nonneg (r • embed x),
    norm_le_norm_sub_add (w.val.2 i).center (r • embed x),
    Current.Multiple.radius_le_norm (w.val.2 i).center,
    mul_pos hp₀ ((w.val.2 i).last_pos F.ratio_ge)]

theorem enclosure (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hu : u ≤ 1) (r : ℝ) (X : Finset Site) :
    ∃ q : Flow.Sphere, q.1 = 0 ∧ 2 ≤ q.2.val ∧ ∀ w : Fiber G u r X, Enclosure F w.val q := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 2
    (Shield.Frontier.Letter.Activation.Record.Arc.extent r X * F.protect)) F.period_gt
  let q : Flow.Sphere := (0,F.tone (m:ℤ))
  have hq : q.2.val = F.period^m := zpow_natCast _ _
  refine ⟨q,rfl,((le_max_left ..).trans hm.le).trans_eq hq.symm,?_⟩
  exact enclosure_at hf hp hl he hu rfl ⟨(m:ℤ),rfl⟩
    (((le_max_right ..).trans hm.le).trans_eq hq.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
