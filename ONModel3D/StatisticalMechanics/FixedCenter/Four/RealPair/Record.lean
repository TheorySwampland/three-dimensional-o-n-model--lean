module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Result
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! A noisy reading at the pendant multiplies the comparison cost by
a factor depending only on the scalar reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

open ProbabilityTheory

theorem record_ratio {a e : ℝ} (ha : |a| ≤ 1) (he : |e| ≤ 1) (z : ℝ) :
    gaussianPDFReal a 1 z ≤ Real.exp (1 + 4 * |z|) * gaussianPDFReal e 1 z := by
  have hprod {u : ℝ} (hu : |u| ≤ 1) : |u * z| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  have hsq : e ^ 2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) he (n := 2)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith only [(abs_le.mp (hprod ha)).2, (abs_le.mp (hprod he)).1, hsq,
    sq_nonneg a, abs_nonneg z]

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {r : V → ℝ}
variable {c : Fin N}

theorem record_diagonal (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hb : ∀ v, h v b = 0) (hbd : b ≠ d) (hbc : b ≠ c)
    (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (hgb : Blind b g)
    (i k x : V) (hix : i ≠ x) (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1)
    (hcomp : ∀ σ : V → Spin N, ∀ t : Spin N,
      g (fun v => (σ v).val) ≤ Real.exp 2 * g (fun v => (update σ i t v).val)) (z : ℝ) :
    constant N * Real.exp (-1 - 4 * |z|) *
        shell J h (fun y => y i b * y k b * (g y * gaussianPDFReal (y i c) 1 z)) 1 ≤
      shell J h (fun y => y i b * y k b * (y i d) ^ 2 * (g y * gaussianPDFReal (y i c) 1 z)) 1 := by
  let f (y : V → SpinSpace N) := g y * gaussianPDFReal (y i c) 1 z
  have hf : Continuous f := by
    unfold f gaussianPDFReal
    fun_prop
  have hp (y : V → SpinSpace N) : 0 ≤ f y := mul_nonneg (hg y) (gaussianPDFReal_nonneg _ _ _)
  have hf' : Blind b f := fun ε y => by simp only [f, hgb ε y, flip_ne _ _ _ hbc.symm]
  rw [show -1 - 4 * |z| = -(1 + 4 * |z|) by ring]
  refine diagonal_extra hJ hJ0 hb hbd hf hp hf' i k x hix hj hh _ fun σ t => ?_
  have hr := record_ratio (Moderate.Site.abs_spin_le (σ i) c)
    (Moderate.Site.abs_spin_le (update σ i t i) c) z
  refine (mul_le_mul (hcomp σ t) hr (gaussianPDFReal_nonneg _ _ _)
    (mul_nonneg (Real.exp_pos _).le (hg _))).trans_eq ?_
  unfold f
  rw [Real.exp_add 2 (1 + 4 * |z|)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
