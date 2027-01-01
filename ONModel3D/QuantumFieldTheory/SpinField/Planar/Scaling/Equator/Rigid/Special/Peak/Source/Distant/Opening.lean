module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Ring.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Small
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed positive aperture separates the two forms of transfer.
All costs are chosen before the frame and its two holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Source.Distant
open Source.Tail.Band (Guard Allow)
variable {R U N τ δ : ℝ}

open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
variable {ν : Construction.Mesh.Grid.Law} {c : Primitive.Control} {D p η : ℝ}

structure Opening {B : ℝ} {ν : Construction.Mesh.Grid.Law} {c : Primitive.Control}
    (S : Shell ν B c) (b : ℝ) : Prop where
  unit : b ∈ Ioc (0:ℝ) 1
  small : 34*b ≤ 1
  inner : S.T.margin*b ≤ 1/10^9

theorem opening (S : Shell ν B c) : ∃ b, Opening S b := by
  have h := S.T.margin_ge
  have hp : 0 < S.T.margin := by linarith only [h]
  refine ⟨(1/10^9)/S.T.margin,⟨⟨by positivity,?_⟩,?_,?_⟩⟩
  · rw [div_le_iff₀ hp]; linarith only [h]
  · rw [← mul_div_assoc,div_le_iff₀ hp]; linarith only [h]
  rw [mul_div_cancel₀ _ hp.ne']

theorem ready_time (c : Primitive.Control) (hb : 0 < b) :
    ∃ N : ℝ, ∀ M ≥ N, exp (-(c.c*M)) ≤ b/64 ∧ 5 ≤ b/64*exp M := by
  refine ⟨max (log (b/64) * (-1)/c.c) (log (5/(b/64))),fun M hM => ?_⟩
  have hc := c.rate
  rw [← Real.le_log_iff_exp_le (by positivity),mul_comm (b/64),← div_le_iff₀ (by positivity),
    ← Real.log_le_iff_le_exp (by positivity)]
  exact ⟨by linarith only [(div_le_iff₀ hc).mp ((le_max_left ..).trans hM)],
    (le_max_right ..).trans hM⟩

def totalCost (S : Shell ν B c) (b U η : ℝ) :=
  |localCost S.P S.T c.cost S.K S.σ b (S.T.margin*b)| + |ringCost S.P.A c.cost U b η|

theorem total_le {L J : ℝ} (ha : 0 < a) (hd : 0 < d) (hr : 1 ≤ R) (hH : 1 ≤ H)
    (hk : |L| + |J| ≤ K) (hη : η ∈ Icc 0 δ) :
    L*H*a*d + J*a*d*R^η ≤ K*H*a*d*R^δ := by
  have he := zero_le_one.trans hH
  have hu := rpow_le_rpow_of_exponent_le hr hη.2
  have hv := one_le_rpow hr (hη.1.trans hη.2)
  have hp := zero_le_one.trans hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk he) ha.le) hd.le)
      (rpow_nonneg hp _))
  simp only [add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hv)
    gcongr
    exact le_abs_self _
  refine mul_le_mul ?_ hu (rpow_nonneg hp _) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self J).trans (le_mul_of_one_le_right (abs_nonneg _) hH)) ha.le) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
