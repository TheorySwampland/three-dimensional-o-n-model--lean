module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Room
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two masks without multiplying overlapping paid
readings. Cut a fresh small hole at the sensor in the displaced
background, then join disjoint small guards in one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}

theorem Room.exchange (h : Room F p.x q.x b u r)
    (hp : F.Fits p b) (hq : F.Fits q b)
    (hr : F.Ready P r) (hf : PositiveSource f B)
    (hx : Paid (F.region p.x b) (F.site (F.blank u q.x f))
      (p.value - F.mask b p.x (F.blank u q.x f) p.value) M) :
    Paid (F.region p.x r) (F.site f)
      (F.mask u q.x f (p.value*q.value) - F.mask r p.x f (p.value*q.value))
      (P.A * q.charge * M +
        P.A * p.charge * (P.A * q.charge) * (expense (8*r) * P.C)) := by
  have hg := hf.blank F u q.x
  have hρ := hr.smooth
  have hb := h.positive
  have hu := hb.trans_le h.order.1
  have hi := ((hq.mono h.order.1).inside hρ).trans h.region
  have hs := (hq.mono h.order.1).blank_zero (f := f) hρ hu
  have h₁ := product P.wall q hi (Frame.site_nonneg hρ hg.nonneg) hs (h.clear hq hρ) hx
  rw [sub_mul] at h₁
  have h₂ := hp.paid_join hq hb hr hg (by linarith only [h.gap,hb])
    (by linarith only [h.large,h.order.1])
  rw [nested_small hb h.small] at h₂
  have h₃ := h₁.trans h₂
  have hw : F.ρ ≤ b := by
    unfold Frame.Fits at hp
    linarith only [hp,exp_pos (-F.t),
      show 0 ≤ 8 * (p.n:ℝ) / exp F.t by positivity]
  have hd := (Frame.covers_removed hρ hr.large (hw.trans h.order.1) q.x f).mono h.region
  have he := Frame.mask_restore hρ hf hd h₃
  rw [Frame.mask_sub,nested_large hρ hu h.large hf.toCompactSource] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
