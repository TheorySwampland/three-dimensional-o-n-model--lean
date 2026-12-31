module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine error transported from a larger wall grows by at
most one inverse power, including both losses in the magnetic leg. -/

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

theorem decayCost_shift (T : Rate ν) (hu : 0 < u) (hv : 0 < v) (hd : v ≤ d) :
    decayCost T u (v/64) ≤ decayCost T u (d/64) * (d/v) := by
  have hd' := hv.trans_le hd
  have h₁ : 1 ≤ d/v := (one_le_div hv).mpr hd
  have h₂ : (d/v)^(T.β+T.E.α) ≤ d/v :=
    (rpow_le_rpow_of_exponent_le h₁
      (show T.β+T.E.α ≤ 1 by linarith only [T.power.2,T.E.test.small])).trans_eq (rpow_one _)
  have h₃ : (v/64)^(-T.β) = (d/64)^(-T.β) * (d/v)^T.β := by
    rw [rpow_neg (by positivity),rpow_neg (by positivity),inv_mul_eq_div,← div_rpow
      (by positivity) (by positivity)]
    rw [← one_div,← one_rpow T.β,← div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have h₄ : (u/(v/64))^T.E.α = (u/(d/64))^T.E.α * (d/v)^T.E.α := by
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂
    (decayCost_pos T hu (by positivity)).le)
  rw [decayCost,decayCost,h₃,h₄,rpow_add (by positivity : 0 < d/v)]
  ring

theorem Costs.remainder_pos (c : Costs ν) (hu : 0 < u) (hv : 0 < v) :
    0 < c.remainder u v := by
  have ha := c.positive
  have hb := c.sensor.positive
  exact add_pos (decayCost_pos _ hu hv) (by positivity)

theorem Costs.remainder_shift (c : Costs ν) (hu : 0 < u) (hv : 0 < v) (hd : v ≤ d) :
    c.remainder u (v/64) ≤ c.remainder u (d/64) * (d/v) := by
  have ha := c.positive
  have hb := c.sensor.positive
  rw [remainder,remainder,add_mul _ _ (d/v)]
  exact add_le_add (decayCost_shift c.rate hu hv hd) (le_mul_of_one_le_right
    (by positivity : 0 ≤ (1+c.A)*(2*c.B*u^(1/4:ℝ))) ((one_le_div hv).mpr hd))

def Costs.needed (c : Costs ν) := 4096*(c.rate.E.c:ℝ)

theorem Costs.needed_le (c : Costs ν) (hu : 0 < u) (hv : c.needed*u ≤ v) :
    64*(c.rate.E.c:ℝ)*u ≤ v/64 ∧ u ≤ v := by
  have he : (16:ℝ) ≤ c.rate.E.c := by exact_mod_cast c.rate.E.size
  unfold needed at hv
  constructor <;> linarith only [hv,hu,mul_le_mul_of_nonneg_right he hu.le]

theorem Place.radius (h : Place F u c) (hv : c.needed*u ≤ v) :
    4096*core F u ≤ Count.inner (exp F.t) v := by
  have he := c.rate.E.size
  have hl := (c.needed_le h.aperture.1 hv).1
  have hp : 0 < v/64 := lt_of_lt_of_le (by have := h.aperture.1; positivity) hl
  have ht : 1 ≤ v/64*exp F.t := by
    have hh : (16:ℝ) ≤ c.rate.E.c := by exact_mod_cast he
    have ht : u ≤ v/64 := by linarith only [hl,h.aperture.1,
      mul_le_mul_of_nonneg_right hh h.aperture.1.le]
    linarith only [h.fine,mul_le_mul_of_nonneg_right ht (exp_pos F.t).le]
  have hr := (Count.outer_gain c.rate.E (exp_pos _) h.fine hp ht hl).1
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < c.rate.E.c)).trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
