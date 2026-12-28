module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Interval
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Response
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Data
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Linear

/-! Local responses of the second harmonic on an even periodic cube.
Charge comparison gives the upper bound by the mixed sine kernel, and
the sign of the transverse derivative gives the lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (gap tilt continuous_action continuous_tilt total_eq)
open Critical.Activation (total continuous_total)
open LeeYang (mean covariance covariance_comm)
open LayerBridge.Capacity (covariance_sub covariance_scale)
open Average.Rotor (X Y continuous_X continuous_Y)
open Stiffness.Slab (torusKernel)

variable {h : ℝ} {L : Side}

def rotor (L : Side) (hh : 0 ≤ h) : Average.Rotor (Cube L) (Torus.Edge L) where
  u := Prod.fst
  v := FixedCenter.Large.target (project L)
  J := fun _ => betaChi
  f := fun _ => h
  off := Torus.off
  ferro _ := betaChi_pos.le
  field _ := hh

theorem rotor_spin (L : Side) (hh : 0 ≤ h) :
    (rotor L hh).spin = tilt (N := 2) betaChi (project L) 0 h :=
  (Kernel.tilt_eq_act ..).symm

/-- cos(2θ) at the given site, before taking any expectation. -/
def second {V : Type} (x : V) : (V → Spin 2) → ℝ := Probe.charge 0 1 [x,x]

theorem continuous_second {V : Type} (x : V) : Continuous (second x) :=
  Average.continuous_charges _ _ _

theorem second_eq {V : Type} (x : V) :
    second x = fun σ => 1 - 2 * (Y x σ * Y x σ) := by
  funext σ
  have he := Average.Rotor.bond_eq x x σ
  rw [Average.Rotor.bond, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at he
  rw [second,Probe.charge_pair]
  change X x σ * X x σ - Y x σ * Y x σ = _
  linarith only [he]

theorem second_mean (L : Side) (h : ℝ) :
    mean (tilt betaChi (project L) 0 h) (second 0) =
      gap betaChi (project L) (N := 2) 0 1 h := by
  rw [second, Probe.charge_pair, gap]
  simp only [sq]

/-- The mixed sine kernel with one charge-two endpoint and one ordinary endpoint. -/
def periodicMixed (L : Side) (h : ℝ) (z : Cube L) : ℝ :=
  2 * mean (tilt betaChi (project L) 0 h) (fun σ => X 0 σ * Y 0 σ * Y z σ)

/-- The response to a field at a single site. -/
def periodicResponse (L : Side) (h : ℝ) (z : Cube L) : ℝ :=
  covariance (tilt betaChi (project L) 0 h) (second 0) (X z)

theorem periodic_nonneg (hh : 0 ≤ h) (z : Cube L) : 0 ≤ periodicResponse L h z := by
  have hc := continuous_tilt betaChi (project L) (0 : Fin (2 : ℕ+)) h
  have hy := (continuous_Y (0 : Cube L)).fun_mul (continuous_Y 0)
  have ht := (rotor L hh).transverse_antitone 0 0 z
  rw [rotor_spin] at ht
  rw [periodicResponse, covariance_comm, second_eq,
    covariance_sub (G := fun _ => 1) hc (continuous_X z) continuous_const (hy.const_mul 2),
    FixedCenter.Large.Radial.covariance_const hc, covariance_scale, covariance_comm]
  exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos zero_le_two ht)

theorem periodic_le_mixed (hh : 0 ≤ h) (z : Cube L) :
    periodicResponse L h z ≤ periodicMixed L h z := by
  have ht := (rotor L hh).pair_cov 0 0 z
  rw [rotor_spin, ← two_mul] at ht
  exact ht

theorem periodic_mixed_le (h : ℝ) (z : Cube L) :
    periodicMixed L h z ≤ 2 * torusKernel (N := 2) 0 1 betaChi h (project L) z := by
  rw [periodicMixed, Kernel.tilt_eq_act, Stiffness.Slab.act_eq]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  simp only [mul_assoc]
  exact (abs_le.mp (ExternalField.Decay.abs_triple_le (u := Prod.fst)
    (v := FixedCenter.Large.target (project L)) (J := fun _ => betaChi)
    (w := Stiffness.Slab.profile (N := 2) 0 (fun _ => h)) (A := 0)
    (a := 1) (j := 0) (fun _ => betaChi_pos.le)
    (Stiffness.Slab.profile_free (by decide)) (fun _ => rfl) (by decide) 0 0 z)).2.trans_eq
    (Stiffness.Slab.kernel_eq _ _).symm

theorem periodic_ward (L : Side) (hh : 0 ≤ h) :
    h * (∑ z, periodicMixed L h z) = 2 * gap betaChi (project L) (N := 2) 0 1 h := by
  have ht := (rotor L hh).triple_ward 0 0
  rw [Average.Rotor.mixed_charge,rotor_spin] at ht
  have he : (rotor L hh).f = fun _ => h := rfl
  rw [he,← Finset.mul_sum] at ht
  simp only [periodicMixed,← Finset.mul_sum]
  rw [mul_left_comm, ht]
  exact congrArg (2 * ·) (second_mean L h)

theorem periodic_deriv (L : Side) (h : ℝ) :
    HasDerivAt (gap betaChi (project L) (N := 2) 0 1)
      (∑ z, periodicResponse L h z) h := by
  rw [show gap betaChi (project L) (N := 2) 0 1 =
    fun v => mean (tilt betaChi (project L) 0 v) (second 0) from
      funext fun v => (second_mean L v).symm]
  have ht := LeeYang.mean_deriv (continuous_action betaChi (project L))
    (continuous_second 0) (continuous_total 0 (Cube L)) h
  refine ht.congr_deriv ?_
  change covariance (tilt betaChi (project L) 0 h) (second 0) (total 0) = _
  rw [show total (0 : Fin (2 : ℕ+)) (T := Cube L) =
      LeeYang.projection (fun _ => 1) 0 from funext fun σ => total_eq 0 σ,
    Stiffness.Slab.covariance_sum (continuous_tilt ..) (continuous_second _)]
  simp only [one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
