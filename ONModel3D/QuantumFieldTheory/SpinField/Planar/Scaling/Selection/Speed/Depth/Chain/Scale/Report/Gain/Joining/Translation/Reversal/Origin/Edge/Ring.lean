module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The annulus between the lattice window and the centered radial cutoff has a bounded integral at the borderline third power. -/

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


open Metric (ball)
open scoped ENNReal

def outer (L : ℝ) : Set Space := {z | L ≤ ‖z‖}

theorem outer_measurable (L : ℝ) : MeasurableSet (outer L) :=
  measurableSet_le measurable_const measurable_norm

theorem exterior (hr : 0 < r) (hn : 1 ≤ n) (hL : L ≤ r*n/2) :
    (region r (box n))ᶜ ⊆ outer L :=
  fun _ hz => hL.trans (beyond hr hn (Finset.Subset.refl _) hz)

def annulus (L r : ℝ) (n : ℕ) := outer L \ (region r (box n))ᶜ

theorem annulus_ball (hr : 0 < r) (hn : 1 ≤ n) {p : ℝ} (hu : r*n/2 ≤ L*p) :
    annulus L r n ⊆ ball (0:Space) (L * (8*p)) := by
  intro z hz
  have hz' : z ∈ region r (box n) := not_not.mp hz.2
  rw [Metric.mem_ball,dist_zero_right]
  linarith only [within hr hn hz',hu]

theorem annulus_integral (hr : 0 < r) (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hu : r*n/2 ≤ L*p) (hK : 0 ≤ K)
    {f : Space → ℝ} (hf : ∀ᵐ z ∂volume.restrict (outer L), ‖f z‖ ≤ K * (‖z‖⁻¹)^3) :
    ‖∫ z in annulus L r n, f z‖ ≤ K * ((8*p)^3 * unitVolume) := by
  have hs := annulus_ball hr hn hu
  have hv : volume (ball (0:Space) (L * (8*p))) < ⊤ := measure_ball_lt_top
  have hd : MeasurableSet (annulus L r n) :=
    (outer_measurable L).diff (region_measurable _ _).compl
  have he : ∀ᵐ z ∂volume.restrict (annulus L r n), ‖f z‖ ≤ K * (L⁻¹)^3 := by
    filter_upwards [ae_restrict_mem hd,ae_restrict_of_ae_restrict_of_subset
      (show annulus L r n ⊆ outer L from Set.sdiff_subset) hf] with z hz h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hL hz.1) _) hK)
  refine (norm_setIntegral_le_of_norm_le_const_ae ((measure_mono hs).trans_lt hv) he).trans
    ((mul_le_mul_of_nonneg_left (measureReal_mono hs hv.ne) (by positivity)).trans_eq ?_)
  rw [ball_volume _ (by positivity)]
  field_simp

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
