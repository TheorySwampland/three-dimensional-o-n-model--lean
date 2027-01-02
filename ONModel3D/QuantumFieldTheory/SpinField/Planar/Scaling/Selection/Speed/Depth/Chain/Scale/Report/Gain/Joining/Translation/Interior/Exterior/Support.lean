module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the exterior bound to all diagrams on a fixed set of sites, with the actual Euclidean volume norm. -/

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

open Shield.Frontier.Letter.Activation.Record.Far (norm_coordinate)
open Acceleration.Start.Transfer (amount)

variable {J : Type} [CommRing J] [Algebra ℝ J] {c : ℝ} {I : Flow.Family → Point 2 → J}
    {μ : Module.Dual ℝ J}

theorem Decays.support (h : Decays F G η c I μ) (hf : 2 ≤ F.protect)
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.protect = F.protect)
    (hu : u ≤ 1) (hη : η.val ≤ a.val) (r : ℝ) (X : Finset Site) :
    ∃ L K : ℝ, 0 < L ∧ 0 ≤ K ∧ ∀ w : Fiber G u r X, ∀ z : Volume.Space, L ≤ ‖z‖ →
      Acceleration.Start.Transfer.amount c w.val * ‖μ (I w.val (WithLp.ofLp z))‖ ≤ K * Slot.price G a.val w.val * (‖z‖⁻¹)^6 := by
  obtain ⟨q,hq,hq',hw⟩ := enclosure hf hp hl he hu r X
  obtain ⟨R,B,hR,hB,hB'⟩ := h
  have hs := q.2.property
  refine ⟨R*q.2.val,B * exp (η.val * entryCharge G X q) * q.2.val^3,
    mul_pos hR hs,by positivity,fun w z hz => ?_⟩
  rw [norm_coordinate] at hz
  rw [Real.norm_eq_abs,norm_coordinate]
  have hh := initial_price hf (hw w) (one_le_two.trans (hf.trans_eq he.symm)) hu
    w.property hq' (ratios hp hl) hη
  refine (hB' (hw w) hq _ hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_pos hs 3).le) (by positivity)) hB).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
