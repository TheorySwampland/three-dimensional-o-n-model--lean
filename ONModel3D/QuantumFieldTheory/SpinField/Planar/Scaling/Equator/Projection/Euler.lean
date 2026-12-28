module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Axis
import all UniqueCFT.Conformal.WardPatch
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneity from the time Ward equation

Translating every argument by one unit of time adds twice the radial
direction and one constant translation to the Ward velocity. The
resulting Euler equation integrates on the whole positive ray.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Euler

open QFTInfra.Foundation Filter UniqueCFT
open ConformalFieldTheory.Ward (Germ)
open scoped Topology

variable {n : ℕ} {Δ : ℝ} {S : Config 2 n → ℝ}
    (ha : AnalyticOnNhd ℝ S {x | Function.Injective x})
    (ht : ∀ x, Function.Injective x → ∀ b : Point 2, S (fun i => x i + b) = S x)

private def axis (n : ℕ) : Config 2 n := fun _ => Pi.single 0 1

private theorem line {x : Config 2 n} (hd : DifferentiableAt ℝ S x) (v : Config 2 n) :
    HasDerivAt (fun t : ℝ => S (x + t • v)) (fderiv ℝ S x v) 0 := by
  have he : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h : DifferentiableAt ℝ S (x + (0:ℝ) • v) := by simpa using hd
  simpa only [Function.comp_def, zero_smul, add_zero] using h.hasFDerivAt.comp_hasDerivAt 0 he

private theorem axis_move (x : Config 2 n) :
    timeWardVelocity (x + axis n) = timeWardVelocity x + (2 : ℝ) • x + axis n := by
  funext i
  simpa only [timeWardVelocity, Pi.add_apply, axis, Pi.smul_apply, one_smul,
    one_pow, mul_one] using wardVector_time_translate (x i) 1

private theorem axis_time (x : Config 2 n) :
    ∑ i, (x + axis n) i 0 = (∑ i, x i 0) + n := by
  simp only [axis, Pi.add_apply, Pi.single_eq_same, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

include ha ht

private theorem axis_derivative {x : Config 2 n} (hx : Function.Injective x) :
    fderiv ℝ S x (axis n) = 0 :=
  (line (ha x hx).differentiableAt (axis n)).unique
    ((hasDerivAt_const (0:ℝ) (S x)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ht x hx (t • Pi.single 0 1)))

private theorem move_derivative {x : Config 2 n} (hx : Function.Injective x)
    (v : Config 2 n) : fderiv ℝ S (x + axis n) v = fderiv ℝ S x v := by
  have hy : Function.Injective (x + axis n) := fun _ _ h => hx (add_right_cancel h)
  apply (line (ha _ hy).differentiableAt v).unique
  apply (line (ha _ hx).differentiableAt v).congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have he : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by simpa using hc.tendsto 0
  filter_upwards [he ((isOpen_distinct_config n).mem_nhds hx)] with t h
  rw [add_right_comm]
  exact ht _ h (Pi.single 0 1)

theorem derivative (hg : Germ Δ S) {x : Config 2 n} (hx : Function.Injective x) :
    fderiv ℝ S x x = (-(n : ℝ) * Δ) * S x := by
  have hy : Function.Injective (x + axis n) := fun _ _ h => hx (add_right_cancel h)
  have h₁ := hg.everywhere ha _ hy
  have h₀ := hg.everywhere ha _ hx
  have he : S (x + axis n) = S x := ht x hx (Pi.single 0 1)
  rw [timeWardOperator, axis_time, move_derivative ha ht hx, axis_move, map_add, map_add,
    map_smul, smul_eq_mul, axis_derivative ha ht hx, he] at h₁
  rw [timeWardOperator] at h₀
  linear_combination (h₁ - h₀) / 2

theorem homogeneous (hg : Germ Δ S) {x : Config 2 n} (hx : Function.Injective x)
    {r : ℝ} (hr : 0 < r) : S (r • x) = r ^ (-(n : ℝ) * Δ) * S x := by
  let d := (n : ℝ) * Δ
  let F := fun t : ℝ => t ^ d * S (t • x)
  have hd (t : ℝ) (ht' : 0 < t) : HasDerivAt F 0 t := by
    have hy : Function.Injective (t • x) :=
      fun _ _ h => hx (smul_right_injective _ ht'.ne' h)
    have he : t * fderiv ℝ S (t • x) x = -d * S (t • x) := by
      simpa only [d, map_smul, smul_eq_mul, neg_mul] using derivative ha ht hg hy
    have hs : HasDerivAt (fun s : ℝ => S (s • x)) (fderiv ℝ S (t • x) x) t := by
      simpa only [Function.comp_def, one_smul] using
        (ha _ hy).differentiableAt.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).smul_const x)
    apply ((Real.hasDerivAt_rpow_const (p := d) (.inl ht'.ne')).mul hs).congr_deriv
    rw [Real.rpow_sub_one ht'.ne']
    have hh : t ^ d / t * t = t ^ d := div_mul_cancel₀ _ ht'.ne'
    linear_combination t ^ d / t * he - fderiv ℝ S (t • x) x * hh
  have hF : DifferentiableOn ℝ F (Set.Ioi 0) :=
    fun t ht' => (hd t ht').differentiableAt.differentiableWithinAt
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hF
    (fun t ht' => (hd t ht').deriv) hr zero_lt_one
  simp only [F, Real.one_rpow, one_smul, one_mul] at h
  rw [neg_mul, Real.rpow_neg hr.le, ← h,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Euler
end
