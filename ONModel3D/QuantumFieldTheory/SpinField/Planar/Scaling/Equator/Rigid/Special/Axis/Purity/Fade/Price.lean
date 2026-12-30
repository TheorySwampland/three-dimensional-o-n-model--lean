module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import Mathlib.Tactic.Ring

/-! A matrix with nonnegative entries gives a nonnegative reading. Its
wall prediction is at most the matrix norm, by the quadratic form on the
square roots of the row probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Recovery.Plane.Sheet.Mirror
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral freeCube_interior)
open Equator.Plane.Bridge (row_weight)
open UniqueCFT.Entropy (weight)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {s : Finset Bit} (M : Matrix (Row s) (Row s) ℂ)

/-- The real reading of the digit kernel. -/
def reading (σ : Config) : ℝ :=
  ∑ x, ∑ y, (M x y).re * entry (gate x y) σ

theorem reading_bounded : IsBoundedObservable (reading M) :=
  IsBoundedObservable.sum _ fun x => IsBoundedObservable.sum _ fun y =>
    (entry_bounded (gate x y)).smul (M x y).re

theorem reading_nonneg (hm : ∀ x y, 0 ≤ M x y) (σ : Config) : 0 ≤ reading M σ :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Complex.nonneg_iff.mp (hm x y)).1 (entry_nonneg _ _)

theorem reading_support : DependsOn (reading M) (neighborhood (area s) : Set Site) := by
  intro σ τ he
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg ((M x y).re * ·) (entry_support (gate x y) he)

theorem reading_kernel (hm : ∀ x y, 0 ≤ M x y) (σ : Config) :
    (reading M σ : ℂ) = Assembly.kernel M σ := by
  change _ = ∑ p : Row s × Row s, M p.1 p.2 * Block.value (gate p.1 p.2) σ
  rw [reading,Complex.ofReal_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : ((M x y).re : ℂ) = M x y := Complex.ext rfl (Complex.nonneg_iff.mp (hm x y)).2
  rw [Complex.ofReal_mul,he,entry_complex]

private theorem quadratic (μ : ProbabilityMeasure Config) :
    ∑ x, ∑ y, (M x y).re * (Real.sqrt (μ.toMeasure.real (hit x)) *
      Real.sqrt (μ.toMeasure.real (hit y))) ≤ ‖M‖ := by
  let v := Wave.full (data μ) s
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row s) M
  have hv : ‖v‖ = 1 := Wave.norm_full _ _
  have ht : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
  have h : (⟪v,T v⟫_ℂ).re ≤ ‖M‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hv,one_mul]
    exact (T.le_opNorm v).trans_eq (by rw [ht,hv,mul_one])
  refine le_of_eq_of_le ?_ h
  rw [PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hv' (x : Row s) : v x = (Real.sqrt (μ.toMeasure.real (hit x)) : ℂ) := by
    rw [← row_weight]
    rfl
  have he : (T v) x = ∑ y, M x y * v y := rfl
  rw [RCLike.inner_apply',hv',he,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hv']
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero]
  ring

/-- A nonnegative contraction costs at most one, independently of its dimension. -/
theorem reading_price (hm : ∀ x y, 0 ≤ M x y) {r : ℕ} (hr : 0 < r)
    (hs : neighborhood (area s) ⊆ box r) : prediction (reading M) r ≤ ‖M‖ := by
  have hb := reading_bounded M
  refine (prediction_le_integral hr hb.1 (hb.integrable _)).trans ?_
  simp only [abs_of_nonneg (reading_nonneg M hm _)]
  have hi (x y : Row s) : Integrable (fun σ => (M x y).re * entry (gate x y) σ)
      (freeCube r).toMeasure := ((entry_bounded _).integrable _).const_mul _
  unfold reading
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine le_trans ?_ (quadratic M (freeCube r))
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound (gate x y) hr hs) (Complex.nonneg_iff.mp (hm x y)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
