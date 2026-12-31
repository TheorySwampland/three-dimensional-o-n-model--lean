module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Constant velocities give the exact lattice translation, so the
point derivative can be replaced by the surface before the mask moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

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

open Rigid.Special.WallFilter.Lattice (pair)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)

def unitSpeed (i j : Fin 3) (_ : Site) : ℝ := if j = i then 1 else 0

theorem unit_balance (hu : 0 < u) (hV : F.V = vector (spacing F.t) U) (i : Fin 3) :
    surface F u U (unitSpeed i) = F.translation u i := by
  have hr : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,exp_neg]
  rw [surface,Count.balance _ (F.clip_cut hu).support,Count.corrected_divergence,hr,← hV]
  have he (l j) : diff (spacing F.t) l (unitSpeed i j) = 0 := by
    funext a
    simp [diff,unitSpeed]
  have hp (l j) : pair (F.extent u+1)
      (fun a => F.clip u a * diff (spacing F.t) l (unitSpeed i j) a)
      (Count.corrected (spacing F.t) U F.A l j) = 0 := by simp [he,pair]
  simp only [hp,Finset.sum_const_zero,sub_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [unitSpeed,ite_true,mul_one]
    rfl
  intro j _ hj
  simp [unitSpeed,hj,pair]

theorem Laws.translate_local (h : Laws F u U L c) (hx : ‖x‖ ≤ F.ρ) (i : Fin 3) :
    localized F u (derivative F x i - F.translation u i * F.point x) := by
  have hp := h.place
  have hu := hp.aperture.1
  have he (j : Fin 3) (z : Site) (_ : ‖z‖ ≤ 33*(u*exp F.t)) :
      |unitSpeed i j z| ≤ u⁻¹*u := by
    rw [inv_mul_cancel₀ hu.ne',unitSpeed]
    split <;> norm_num
  have hs := surface_slab c.rate.E c.pin_pos c.pinned c.edge c.edge_pos hu hp.fine h.entries
    (by positivity : 0 ≤ u⁻¹) he
  rw [unit_balance hu h.vector_eq] at hs
  have hl : localized F u (F.translation u i * F.point x) := by
    simpa only [zero_smul,sub_zero] using hs.local_point hp hx 0
  have hd := (hp.gap hx).1
  have hr := dependsOn_box_mono (by omega : core F u ≤ 4096 * core F u)
    (Gradient.support hp.smooth hd i)
  exact ⟨(Gradient.bounded hp.smooth hd i).sub hl.1,
    fun _ _ e => congrArg₂ (· - ·) (hr e) (hl.2 e)⟩

theorem Reach.translate (h : Reach F P c u r d) (hf : PositiveSource f B) (z : Site)
    (hx : ‖x‖ ≤ F.ρ) (ha : Laws F u U L c) (ht : TranslatesPoint F u K) (i : Fin 3) :
    Paid (F.region z d) (F.site f)
      (F.mask r z f (shift z (derivative F x i)) -
        F.mask r z f (shift z (F.translation u i * F.point x)))
      (liftCost P * K) := by
  have hk := (prediction_nonneg ..).trans (ht hx le_rfl i)
  rw [← Frame.mask_sub,← shift_sub]
  exact h.pay_const hf z (ha.translate_local hx i) hk (fun _ hn => ht hx hn i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
