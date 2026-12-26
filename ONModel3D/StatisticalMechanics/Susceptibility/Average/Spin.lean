module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Rotor
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Circle
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Angular readings as unit spins with an axial field. The global Ward
identity with a mixed insertion is used for the same-sign derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram LeeYang
open FixedCenter.Large.Plane
open Stiffness.Slab (act act_eq profile)
open ExternalField.Decay (continuous_coord)
open scoped InnerProductSpace

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

def X (x : V) (σ : V → Spin 2) : ℝ := (σ x).val 0

def Y (x : V) (σ : V → Spin 2) : ℝ := (σ x).val 1

def bond (x y : V) (σ : V → Spin 2) : ℝ := ⟪(σ x).val, (σ y).val⟫_ℝ

def spin : (V → Spin 2) → ℝ := act 0 R.u R.v R.J R.f

def probe : (V → Spin 2) → ℝ := projection R.f 0

omit [Fintype V] in
theorem continuous_X (x : V) : Continuous (X x) := continuous_coord x _

omit [Fintype V] in
theorem continuous_Y (x : V) : Continuous (Y x) := continuous_coord x _

omit [Fintype V] in
theorem continuous_bond (x y : V) : Continuous (bond x y) :=
  (continuous_subtypeVal.comp (continuous_apply x)).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply y))

theorem continuous_spin : Continuous R.spin := Stiffness.Slab.continuous_act _ _ _ _ _

omit [Fintype E] in
theorem continuous_probe : Continuous R.probe := continuous_projection _ _

omit [Fintype V] in
theorem bond_eq (x y : V) (σ : V → Spin 2) :
    bond x y σ = X x σ * X y σ + Y x σ * Y y σ := by
  rw [bond, XY.inner_eq, XY.real_div, re_point, re_point, im_point, im_point]
  rfl

theorem read_spin (p : XY.Charge V) :
    R.read p = mean R.spin (fun σ => XY.re (p (XY.points V σ))) := by
  rw [read, XY.fourier_eq, rate, angleAverage_eq_mean]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]
  rfl

theorem moment_one (x : V) : R.moment x 1 = mean R.spin (X x) := by
  rw [moment, pow_one, read_spin]
  exact congrArg _ (funext fun σ => re_points σ x)

theorem mixed_charge (x y : V) :
    R.mixed x y = mean R.spin (Probe.charge 0 1 [x,y]) := by
  rw [mixed, read_spin, Probe.charge_pair]
  refine congrArg _ (funext fun σ => ?_)
  change XY.re (XY.points V σ x * XY.points V σ y) = _
  rw [XY.real_mul, re_points, re_points, im_points, im_points]

theorem total_probe : R.total = mean R.spin R.probe := by
  have h (x : V) : Continuous (fun σ => R.f x * X x σ) :=
    continuous_const.mul (continuous_X x)
  change ∑ x, R.f x * R.moment x 1 = mean R.spin (fun σ => ∑ x, R.f x * X x σ)
  rw [mean_sum R.continuous_spin h]
  exact Finset.sum_congr rfl fun x _ => by rw [LayerBridge.Capacity.mean_const_mul, moment_one]

theorem spin_charge_nonneg (l : List V) : 0 ≤ mean R.spin (Probe.charge 0 1 l) := by
  rw [spin, act_eq]
  have h := charge_nonneg (u := R.u) (v := R.v) (i := (0 : Fin (2:ℕ+))) (j := 1) (W := 0)
    (by decide) R.ferro R.field (fun _ => ⟨rfl, rfl⟩) l
  rwa [zero_add] at h

theorem admits_spin : Admits 1 R.spin := by
  rw [spin, act_eq]
  exact ExternalField.Decay.admits_graphAction _ _ R.ferro
    (Stiffness.Slab.profile_free (by decide)) (fun _ _ => le_rfl) (fun _ => rfl)

theorem triple_ward (x y : V) :
    ∑ z, R.f z * mean R.spin (fun σ => X x σ * Y y σ * Y z σ) = R.mixed x y := by
  let η : V → Spin 2 := fun _ => FixedCenter.poleSpin 0
  have hr := FixedCenter.Large.Temperature.radius_eq_one
    (show (0:Fin (2:ℕ+)) ≠ 1 by decide)
  have hj : edgeCoupling 0 1 R.u R.v R.J η = R.J := by funext e; simp [edgeCoupling, hr]
  have hf : siteField 0 1 R.f η = R.f := by funext y; simp [siteField, hr]
  have h := sum_triple (a := 0) (b := 1) (u := R.u) (v := R.v) (J := R.J)
    (h := R.f) (σ := η) x y
  simp only [triple, FixedCenter.Large.Plane.split, hr, one_mul, bracket_eq_mean, hj, hf,
    re_points, im_points, XY.real_mul] at h
  rw [mixed_charge, Probe.charge_pair]
  exact h

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
