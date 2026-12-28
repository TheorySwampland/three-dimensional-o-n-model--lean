module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Integer charges on finitely many sites

Characters are products of powers of the circle-valued spin. The real
and imaginary parts are cylinder functions. Moving one unit of charge
across a bond gives the two terms of the local angular identity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

/-- A unit charge at one site. -/
def delta (x : Site) : Site →₀ ℤ := Finsupp.single x 1

/-- The circle-valued character of an integer charge configuration. -/
def phase (k : Site →₀ ℤ) (σ : SpinConfiguration 2) : Circle :=
  k.prod fun x n => XY.point (σ x) ^ n

def cosine (k : Site →₀ ℤ) : Observable := fun σ => XY.re (phase k σ)
def sine (k : Site →₀ ℤ) : Observable := fun σ => XY.im (phase k σ)

theorem phase_add (k l : Site →₀ ℤ) (σ : SpinConfiguration 2) :
    phase (k + l) σ = phase k σ * phase l σ :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem phase_sub (k l : Site →₀ ℤ) (σ : SpinConfiguration 2) :
    phase (k - l) σ = phase k σ / phase l σ := by
  rw [eq_div_iff_mul_eq', ← phase_add, sub_add_cancel]

theorem phase_delta (x : Site) (σ : SpinConfiguration 2) :
    phase (delta x) σ = XY.point (σ x) := by
  rw [phase, delta, Finsupp.prod_single_index (zpow_zero _), zpow_one]

theorem cosine_bond (x y : Site) (σ : SpinConfiguration 2) :
    cosine (delta x - delta y) σ = ⟪(σ x).val, (σ y).val⟫_ℝ := by
  rw [cosine, phase_sub, phase_delta, phase_delta, XY.inner_eq]

theorem continuous_phase (k : Site →₀ ℤ) : Continuous (phase k) := by
  unfold phase Finsupp.prod
  exact continuous_finsetProd _ fun x _ =>
    (XY.point.continuous.comp (continuous_apply x)).zpow _

theorem continuous_cosine (k : Site →₀ ℤ) : Continuous (cosine k) :=
  XY.continuous_re.comp (continuous_phase k)

theorem continuous_sine (k : Site →₀ ℤ) : Continuous (sine k) :=
  XY.continuous_im.comp (continuous_phase k)

theorem cosine_cylinder (k : Site →₀ ℤ) : IsCylinderProbe (cosine k) := by
  obtain ⟨R, hR⟩ := (eventually_subset_box k.support).exists
  refine ⟨.of_continuous (continuous_cosine k), R, ?_⟩
  intro σ τ e
  refine congrArg XY.re (Finsupp.prod_congr fun x hx => ?_)
  rw [e x (hR hx)]

theorem cosine_difference (k l : Site →₀ ℤ) (σ : SpinConfiguration 2) :
    cosine (k - l) σ - cosine (k + l) σ = 2 * sine k σ * sine l σ := by
  simp only [cosine, sine, phase_sub, phase_add, XY.re, XY.im, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Freeze all spins except at `x`, whose circle coordinate is `z`. -/
def pin (σ : SpinConfiguration 2) (x : Site) (z : Circle) : SpinConfiguration 2 :=
  Function.update σ x (XY.point.symm z)

theorem continuous_pin (σ : SpinConfiguration 2) (x : Site) : Continuous (pin σ x) := by
  refine continuous_pi fun y => ?_
  by_cases h : y = x
  · simpa only [pin, h, Function.update_self] using XY.point.symm.continuous
  · simp only [pin, Function.update_of_ne h]
    exact continuous_const

theorem phase_pin (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (x : Site) (u z : Circle) :
    phase k (pin σ x (u * z)) = u ^ k x * phase k (pin σ x z) := by
  let S := insert x k.support
  have he (w : Circle) : phase k (pin σ x w) =
      w ^ k x * ∏ y ∈ S.erase x, XY.point (σ y) ^ k y := by
    rw [phase, Finsupp.prod_of_support_subset _ (Finset.subset_insert x k.support) _
      (fun _ _ => zpow_zero _),
      ← Finset.mul_prod_erase S _ (Finset.mem_insert_self _ _)]
    simp only [pin, Function.update_self, Homeomorph.apply_symm_apply]
    exact congrArg (w ^ k x * ·) (Finset.prod_congr rfl fun y hy => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hy).1])
  rw [he, he, mul_zpow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge
end
