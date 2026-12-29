module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Variation
import Mathlib.Tactic.Linarith

/-! Constrained optimization for the four successive reflections.
At one common minimizer the trace distance estimate holds for every
pair of symmetric marginal readings. The exponential lower bound is
squared because the objective is the logarithm of a product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Filter Set
open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}
variable {P Q : Matrix (G I) (G I) ℝ} {p q : Matrix I I ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (ht : P.trace = 1) (hu : Q.trace = 1)

include hP hQ ht hu

theorem minimum (hL : 0 ≤ L) :
    ∃ h ∈ box I L, IsMinOn (objective P Q) (box I L) h ∧
      ∀ p q : Matrix I I ℝ, p.IsHermitian → q.IsHermitian →
        Shared (tilt P h) p → Shared (tilt Q h⁻¹) q →
        16 * L * nuclear (p-q) ≤ -Real.log (price P h * price Q h⁻¹) := by
  obtain ⟨h,hh,hm⟩ := exists_minimum hP hQ ht hu hL
  exact ⟨h,hh,hm,fun _ _ => at_minimum hP hQ ht hu hh hm hL⟩

theorem half_of_price {M d C : ℝ} (hM : 0 < M) (hd : 0 < d) (hC : C ≤ 4*M)
    (hh : h ∈ box I (M*d)) (hm : IsMinOn (objective P Q) (box I (M*d)) h)
    (hl : Real.exp (-(C*d)) ^ 2 ≤ price P h * price Q h⁻¹)
    (hp : p.IsHermitian) (hq : q.IsHermitian) (ha : Shared (tilt P h) p)
    (hb : Shared (tilt Q h⁻¹) q) :
    nuclear (p-q) ≤ 1/2 := by
  have h₁ := at_minimum hP hQ ht hu hh hm (mul_pos hM hd).le hp hq ha hb
  have h₂ := Real.log_le_log (pow_pos (Real.exp_pos _) 2) hl
  rw [pow_two,← Real.exp_add,Real.log_exp] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (M*d))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hC hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
