module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use an actual allowed period power whose radius is linear in the side of the active box. The carrier may use the full seam width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (exp)
open Shield.Frontier.Letter.Activation.Record.Duhamel (coverRadius radius_two upper_ball)
open Shield.Frontier.Letter.Activation.Route.Trace (enlarge)
open Joining.Translation.Interior.Exterior (ratios padded_gap paddedPrice)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide} {m : ℕ}

set_option maxHeartbeats 1300000

def spanFactor (F : Frame κ) (r : ℝ) := 4*(1+|r|) * F.protect * F.period

theorem spanFactor_pos (hf : 2 ≤ F.protect) (r : ℝ) : 0 < spanFactor F r :=
  mul_pos (mul_pos (by positivity) (two_pos.trans_le hf)) F.period_pos

theorem box_sphere (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hu : u ≤ 1) (r : ℝ) (m : ℕ) :
    ∃ q : Flow.Sphere, q.1 = 0 ∧ coverRadius r m ≤ q.2.val ∧
      q.2.val ≤ spanFactor F r * (2*(m:ℝ)+1) ∧
      ∀ X ⊆ box m, ∀ w : Fiber G u r X, Enclosure F w.val q := by
  let L := coverRadius r m * F.protect
  have h₀ : 0 < coverRadius r m := two_pos.trans_le (radius_two ..)
  have h₁ := two_pos.trans_le hf
  obtain ⟨ha,hb⟩ := octave_bounds F (mul_pos h₀ h₁)
  let q : Flow.Sphere := (0,F.tone (F.octave L + 1))
  have hq : q.2.val = F.period^(F.octave L) * F.period := by
    change F.period^(F.octave L + 1) = _
    rw [zpow_add₀ F.period_pos.ne',zpow_one]
  have hq₀ : L < q.2.val := hb.trans_eq hq.symm
  refine ⟨q,rfl,(le_mul_of_one_le_right h₀.le (one_le_two.trans hf)).trans hq₀.le,?_,?_⟩
  · rw [hq]
    exact (mul_le_mul_of_nonneg_right ha F.period_pos.le).trans_eq
      (by unfold coverRadius spanFactor; ring)
  intro X hX w
  have hw := w.property
  rw [Carrier,he,ratios hp hl] at hw
  refine ⟨⟨hw.1,?_⟩,⟨F.octave L+1,rfl⟩,?_⟩
  · simpa only [Frame.Tuned,Frame.octave,hp] using hw.2.1
  intro i
  obtain ⟨x,hx,hi⟩ := hw.2.2 i
  have h₂ : ‖r • embed x‖ ≤ |r| * m := by
    rw [norm_smul,Real.norm_eq_abs,embed_norm]
    exact mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp (hX hx)) (abs_nonneg _)
  rw [Inside,show q.1 = (0:QFTInfra.Foundation.Point 2) from rfl,sub_zero]
  refine lt_trans ?_ ((lt_div_iff₀ h₁).mpr hq₀)
  unfold coverRadius
  linarith only [hi,hu,h₂,norm_le_norm_sub_add (w.val.2 i).center (r • embed x),
    Current.Multiple.radius_le_norm (w.val.2 i).center,
    mul_pos h₁ ((w.val.2 i).last_pos F.ratio_ge),abs_nonneg r,
    Nat.cast_nonneg (α := ℝ) m,mul_nonneg (abs_nonneg r) (Nat.cast_nonneg m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
