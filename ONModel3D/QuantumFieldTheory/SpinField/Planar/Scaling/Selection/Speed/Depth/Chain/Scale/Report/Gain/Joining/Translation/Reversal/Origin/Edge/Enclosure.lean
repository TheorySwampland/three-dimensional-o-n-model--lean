module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use one permitted circle simultaneously for all words supported in a fixed central set, on every sufficiently large box. -/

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


theorem circles (F G : Frame κ) (T : Tuning κ) (hf : 0 < F.protect)
    (he : G.protect = F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (hr : 0 < r) (R : Finset Site) :
    ∀ᶠ n : ℕ in atTop, ∃ q : Sphere, q.1 = 0 ∧
      q.2.val * F.period^T.hollow ≤ r*n/2 ∧
      r*n/2 ≤ (q.2.val * F.period^T.hollow) * F.period ∧
      ∀ w : Fiber G (r/2) r R, Enclosure F w.val q := by
  obtain ⟨m,hm⟩ := (StatisticalMechanics.eventually_subset_box R).exists
  let L := 2 * (r * m + r/2) * F.protect
  let D := F.period^T.hollow * F.period
  have hD : 0 < D := mul_pos (pow_pos F.period_pos _) F.period_pos
  have hh : ∀ᶠ n : ℕ in atTop, (2*L*D) / r ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop 1] with n hn hn'
  have h₀ : 0 < n := hn'
  obtain ⟨q,hq,hq',h₁,h₂⟩ := circle F T (L := r*n/2) (by positivity)
  refine ⟨q,hq,h₁,h₂,encloses hf hp hl he hr hm hq hq' ?_⟩
  refine le_of_mul_le_mul_right ?_ hD
  change L * D ≤ q.2.val * (F.period^T.hollow * F.period)
  rw [← mul_assoc q.2.val]
  refine le_trans ?_ h₂
  linarith only [(div_le_iff₀ hr).mp hn]

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
