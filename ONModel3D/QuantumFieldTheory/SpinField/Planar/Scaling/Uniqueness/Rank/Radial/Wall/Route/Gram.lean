module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Series
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Weaken
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

/-! The unnormalized covariance is a nonnegative power series in any
one nonnegative change of couplings, including from zero coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

open DotKernel ReflectionKernel
open XY.Current (fourier_inv fourier_le_one fourier_product fourier_product_lower)

variable {I E : Type} [Fintype I] [Fintype E] {A d : E → ℝ}

def mass (q : E → Charge I) (A : E → ℝ) (p r : Charge I) : ℝ :=
  partition q A 1 ^ 2 * mark (XY.fourier q A) p r

theorem mark_mem (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (p r : Charge I) :
    mark (XY.fourier q A) p r ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [mark,sub_nonneg,← fourier_product,mul_comm]
    exact fourier_product_lower q hA p r
  have h := mul_nonneg (fourier_nonneg q hA p) (fourier_nonneg q hA r)
  rw [mark]
  exact (sub_le_self _ h).trans
    (by linarith only [fourier_le_one q A (p*r),fourier_le_one q A (p/r)])

private theorem mass_eq (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (p r : Charge I) :
    both (Heat.Angle.difference p r 1) (exponential 1 (feature q A A 1)) =
      2 * mass q A p r := by
  have he := Heat.Angle.entry_eq (q := q) hA p r 1 1
  refine he.trans ?_
  simp only [Heat.Angle.entry,Heat.Angle.pair,one_div,inv_one,one_mul,
    XY.fourier_one,fourier_inv,mass,mark]
  ring

omit [Fintype I] in
theorem feature_scale (q : E → Charge I) (hd : ∀ e, 0 ≤ d e) {t : ℝ} (ht : 0 ≤ t) :
    exponential 1 (feature q (t • d) (t • d) 1) = exponential t (feature q d d 1) := by
  have hh (e : E) : 0 ≤ (t • d) e := mul_nonneg ht (hd e)
  ext x y
  rw [exponential_apply,exponential_apply,one_mul,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [feature_dot q hd (fun _ => le_rfl),feature_dot q hh (fun _ => le_rfl),
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,mul_assoc]

theorem series (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (hd : ∀ e, 0 ≤ d e)
    (p r : Charge I) : PositiveSeries (fun t => mass q (A + t • d) p r) := by
  let a := feature q d d 1
  let b := feature q A A 1
  let L := Heat.Angle.difference p r 1
  let R := (both L).comp (ContinuousLinearMap.mul ℝ _ (exponential 1 b))
  have he (K) : R K = both L (K * exponential 1 b) :=
    congrArg (both L) (mul_comm (exponential 1 b) K)
  refine ⟨fun n => (n.factorial : ℝ)⁻¹ * R (gram a ^ n) / 2,fun n => ?_,fun t ht => ?_⟩
  · dsimp only
    rw [he]
    exact div_nonneg (mul_nonneg (by positivity) (nonneg_pow_mul a b L n)) zero_le_two
  have hd' (e : E) : 0 ≤ (t • d) e := mul_nonneg ht (hd e)
  have hh := mass_eq q (A := A + t • d) (fun e => add_nonneg (hA e) (hd' e)) p r
  rw [add_comm A (t • d),feature_exp_add q hd' hA,feature_scale q hd ht,add_comm (t • d) A] at hh
  have hr : R (exponential t a) = 2 * mass q (A + t • d) p r :=
    (he _).trans hh
  have hs := (R.hasSum (exponential_series t a)).div_const 2
  rw [hr,mul_div_cancel_left₀ _ two_ne_zero] at hs
  refine hs.congr_fun fun n => ?_
  rw [map_smul,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
