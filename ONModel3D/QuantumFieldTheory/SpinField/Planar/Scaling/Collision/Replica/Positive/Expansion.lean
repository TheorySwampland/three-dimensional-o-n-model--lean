module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Parity
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Basic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.MeasureTheory.Integral.Prod

/-! The horizontal action is a positive sum of terms consisting of a
real character of the common angles times a monomial in the difference
angles. The product of two such terms averages two orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I D : Type}

def atom (p : XY.Charge I) (l : List (Bool × I)) : C(Sample I, ℝ) :=
  ⟨fun z => re (p z.1) * monomial z.2 l,
    ((continuous_re.comp (map_continuous p)).comp continuous_fst).mul
      ((continuous_monomial l).comp continuous_snd)⟩

private theorem atom_mul (p q : XY.Charge I) (l m : List (Bool × I)) :
    atom p l * atom q m =
      (2 : ℝ)⁻¹ • (atom (p * q) (l ++ m) + atom (p / q) (l ++ m)) := by
  ext z
  change re (p z.1) * monomial z.2 l * (re (q z.1) * monomial z.2 m) =
    (2 : ℝ)⁻¹ * (re (p z.1 * q z.1) * monomial z.2 (l ++ m) +
      re (p z.1 / q z.1) * monomial z.2 (l ++ m))
  rw [real_mul,real_div]
  simp only [monomial,List.map_append,List.prod_append]
  ring

variable [Fintype D]

private theorem pow_nonneg (L : C(Sample I,ℝ) →L[ℝ] ℝ) (hL : ∀ p l, 0 ≤ L (atom p l))
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (p : D → XY.Charge I) (l : D → List (Bool × I))
    (n : ℕ) (q : XY.Charge I) (m : List (Bool × I)) :
    0 ≤ L (atom q m * (∑ d, w d • atom (p d) (l d)) ^ n) := by
  induction n generalizing q m with
  | zero =>
    rw [pow_zero,mul_one]
    exact hL q m
  | succ n ih =>
    rw [pow_succ',← mul_assoc,Finset.mul_sum,Finset.sum_mul,map_sum]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,atom_mul,smul_mul_assoc,
      map_smul,smul_eq_mul,add_mul,map_add]
    exact mul_nonneg (hw d) (mul_nonneg (by positivity) (add_nonneg (ih _ _) (ih _ _)))

theorem exp_nonneg [Fintype I] (F : (I → ℝ) → ℝ) (hF : Continuous F) (h₀ : ∀ a, 0 ≤ F a)
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (p : D → XY.Charge I) (l : D → List (Bool × I))
    (q : XY.Charge I) (m : List (Bool × I)) :
    0 ≤ ∫ z : Sample I, atom q m z * F (profile z.2) *
      Real.exp (∑ d, w d * atom (p d) (l d) z) ∂(product I).prod (product I) := by
  let W : C(Sample I,ℝ) :=
    ⟨fun z => F (profile z.2), hF.comp (continuous_profile.comp continuous_snd)⟩
  let L := ReflectionKernel.functional ((product I).prod (product I)) W (ContinuousMap.id _)
  let H := ∑ d, w d • atom (p d) (l d)
  have hL (r : XY.Charge I) (a : List (Bool × I)) : 0 ≤ L (atom r a) := by
    have hr : 0 ≤ ∫ z, re (r z) ∂product I := by simpa [orient] using orient_nonneg [] r
    refine (mul_nonneg hr (monomial_nonneg F hF h₀ a)).trans_eq ?_
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    change re (r z.1) * (F (profile z.2) * monomial z.2 a) =
      F (profile z.2) * (re (r z.1) * monomial z.2 a)
    rw [mul_left_comm]
  have hs := L.hasSum ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) H).mul_left (atom q m))
  have hn (n : ℕ) : 0 ≤ L (atom q m * (((n.factorial : ℝ)⁻¹) • H ^ n)) := by
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    exact mul_nonneg (by positivity) (pow_nonneg L hL w hw p l n q m)
  refine ((hn 0).trans (le_hasSum hs 0 fun n _ => hn n)).trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  change F (profile z.2) * (atom q m z * NormedSpace.exp H z) = _
  unfold H
  rw [Laplace.exp_apply,ContinuousMap.sum_apply,mul_left_comm,← mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive
end
