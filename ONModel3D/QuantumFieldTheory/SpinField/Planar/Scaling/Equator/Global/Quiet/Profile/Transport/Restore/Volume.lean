module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Restore.Pair
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed integrable majorant suffices for the near collision. The volume
of the larger source domain is used only after separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Final.Single (Points)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {n : ℕ} {N R : ℝ}

open Metric

def nearWeight (x : Point 2) :=
  (ball (0:Point 2) 2).indicator (fun y => 1+‖y‖^(-(2:ℝ))) x

def nearMass := ∫ x, nearWeight x

theorem near_nonneg (x : Point 2) : 0 ≤ nearWeight x := by
  unfold nearWeight
  exact indicator_nonneg (fun _ _ => by positivity) _

theorem nearMass_nonneg : 0 ≤ nearMass := integral_nonneg near_nonneg

theorem near_integrable : Integrable nearWeight := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by
    change Module.finrank ℝ (Fin 3 → ℝ) = _
    simp
  have hm : Measurable (fun x : Point 2 => ‖x‖^(-(2:ℝ))) := by fun_prop
  have hi : IntegrableOn (fun x : Point 2 => ‖x‖^(-(2:ℝ))) (ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) (.of_forall fun x => ?_)
      hm.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity),one_mul]
  exact (integrable_indicator_iff measurableSet_ball).mpr
    ((integrableOn_const measure_ball_lt_top.ne).add hi)

theorem local_integral {G : Point 2 → ℝ} (hi : Integrable G) (hD : 1 ≤ D)
    (hu : 10^8*u ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : ∀ x, x ≠ 0 → ‖x‖ ≤ 10^8*u → |G x| ≤ A*(1+‖x‖^(-(2:ℝ))))
    (hf : ∀ x, 10^8*u < ‖x‖ → ‖x‖ ≤ D → |G x| ≤ B)
    (hz : ∀ x, D < ‖x‖ → G x = 0) :
    |∫ x, G x| ≤ A*nearMass+B*(2*D)^3 := by
  let g := (closedBall (0:Point 2) D).indicator (fun _ => B)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have he : (∫ x, g x) = B*(2*D)^3 := by
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,measureReal_def,
      Real.volume_pi_closedBall _ (zero_le_one.trans hD),Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]
  have hv : ∀ᵐ x, |G x| ≤ A*nearWeight x + g x := by
    filter_upwards [Measure.ae_ne volume (0:Point 2)] with x hx
    have h₀ : 0 ≤ g x := indicator_nonneg (fun _ _ => hb) _
    have h₁ := mul_nonneg ha (near_nonneg x)
    rcases le_or_gt ‖x‖ (10^8*u) with h|h
    · refine le_add_of_le_of_nonneg ?_ h₀
      rw [nearWeight,indicator_of_mem (show x ∈ ball (0:Point 2) 2 by
        rw [mem_ball,dist_zero_right]; linarith only [h,hu])]
      exact hn x hx h
    rcases le_or_gt ‖x‖ D with he|he
    · refine le_add_of_nonneg_of_le h₁ ?_
      unfold g
      rw [indicator_of_mem (show x ∈ closedBall (0:Point 2) D by
        rwa [mem_closedBall,dist_zero_right])]
      exact hf x h he
    rw [hz x he,abs_zero]
    exact add_nonneg h₁ h₀
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hi.abs
    ((near_integrable.const_mul A).add hg) hv).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (near_integrable.const_mul A) hg,integral_const_mul,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
