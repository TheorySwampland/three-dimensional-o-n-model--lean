module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Spin
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Linear
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate

/-! Differential bounds at fields with zero entries allowed. The transverse
covariance is nonpositive and the two mixed Ward sums cost one pair each. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open LeeYang
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (splitTwo proj)
open Stiffness.Slab (covariance_sum kernel kernel_ward profile_free act_eq)
open LayerBridge.Capacity (mean_add mean_sub)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

omit [Fintype V] in
theorem triple_eq (x y z : V) :
    Probe.charge 0 1 [z,x,y] = fun σ : V → Spin 2 =>
      Probe.charge 0 1 [x,y] σ * X z σ -
        (X x σ * Y y σ * Y z σ + X y σ * Y x σ * Y z σ) := by
  funext σ
  simp [Probe.charge, X, Y, Complex.mul_re, Complex.mul_im]
  ring

theorem transverse_antitone (x y z : V) :
    covariance R.spin (fun σ => Y x σ * Y y σ) (X z) ≤ 0 := by
  have he : ({0} : Finset (Fin (2 : ℕ+)))ᶜ = {1} := by decide
  have h := Stiffness.Slab.covariance_right_nonneg (u := R.u) (v := R.v) splitTwo
    R.ferro R.field x y z
  rw [he] at h
  simp only [proj, Finset.sum_singleton, covariance_neg_left, neg_nonneg] at h
  exact h

variable [DecidableEq V]

theorem site_cov (x : V) : covariance R.spin (X x) R.probe ≤ R.moment x 1 := by
  rw [moment_one, probe, covariance_sum R.continuous_spin (continuous_X x)]
  have hw : mean R.spin (X x) =
      ∑ z, R.f z * kernel (N := 2) 0 1 R.u R.v R.J R.f x z :=
    kernel_ward (by decide) x
  rw [hw]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (R.field z)
  rw [spin, act_eq, Stiffness.Slab.kernel_eq]
  exact (abs_le.mp (ExternalField.Decay.covariance_le_pair R.ferro
    (profile_free (by decide)) (fun _ _ => le_rfl) (fun _ => rfl)
    (by decide) (by decide) x z)).2

theorem pair_cov (x y z : V) :
    covariance R.spin (Probe.charge 0 1 [x,y]) (X z) ≤
      mean R.spin (fun σ => X x σ * Y y σ * Y z σ) +
      mean R.spin (fun σ => X y σ * Y x σ * Y z σ) := by
  have h := Probe.charge_le (i := 0) (by decide) R.admits_spin R.spin_charge_nonneg z [x,y]
  have h1 := (continuous_charges (0 : Fin (2:ℕ+)) 1 [x,y]).fun_mul (continuous_X z)
  have h2 := ((continuous_X x).fun_mul (continuous_Y y)).fun_mul (continuous_Y z)
  have h3 := ((continuous_X y).fun_mul (continuous_Y x)).fun_mul (continuous_Y z)
  rw [triple_eq, mean_sub _ h1 (h2.fun_add h3) R.continuous_spin,
    mean_add _ h2 h3 R.continuous_spin, mul_comm (mean R.spin _)] at h
  rw [covariance]
  change mean R.spin _ - _ * mean R.spin (fun σ => (σ z).val 0) ≤ _
  linarith only [h]

theorem bond_cov_point (x y z : V) :
    covariance R.spin (bond x y) (X z) ≤
      mean R.spin (fun σ => X x σ * Y y σ * Y z σ) +
      mean R.spin (fun σ => X y σ * Y x σ * Y z σ) := by
  have he : bond x y = fun σ => Probe.charge 0 1 [x,y] σ + 2 * (Y x σ * Y y σ) := by
    funext σ
    rw [bond_eq, Probe.charge_pair]
    unfold X Y
    ring
  have hc : Continuous (fun σ => (2:ℝ) * (Y x σ * Y y σ)) :=
    continuous_const.mul ((continuous_Y x).mul (continuous_Y y))
  rw [he, covariance_comm, LayerBridge.Capacity.covariance_add R.continuous_spin (continuous_X z)
    (continuous_charges _ _ _) hc, LayerBridge.Capacity.covariance_scale, covariance_comm,
    covariance_comm _ (X z)]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (R.transverse_antitone x y z))).trans (R.pair_cov x y z)

/-- The differential bond estimate in disorder/average.md (3). -/
theorem bond_cov (x y : V) :
    covariance R.spin (bond x y) R.probe ≤ 2 * R.mixed x y := by
  rw [probe, covariance_sum R.continuous_spin (continuous_bond x y)]
  refine (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (R.bond_cov_point x y z) (R.field z)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, triple_ward]
  rw [mixed, mixed, mul_comm (PhaseDiagram.XY.evaluation y), two_mul]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
