module

public import ONModel3D.StatisticalMechanics.Prism.Transfer
public import ONModel3D.StatisticalMechanics.Prism.Slope
import MaximalCorrelation.Covariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Log-convexity of the free partition sequence, ising-ii/center.md,
lines 3 and 20–27, and prism/bridge.md, lines 3–12. Even lengths use a
square and odd lengths use the positive transfer form. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

omit [SecondCountableTopology X] [T2Space X] in
theorem pairing_line_left (t : ℝ) (f g h : C(X, ℝ)) :
    A.pairing (t • f + g) h = t * A.pairing f h + A.pairing g h := by
  have hi (p : C(X, ℝ)) : Integrable (fun x => p x * h x) A.ρ :=
    (p.continuous.mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [pairing, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    add_mul, mul_assoc]
  rw [integral_add ((hi f).const_mul _) (hi g), integral_const_mul]

omit [SecondCountableTopology X] [T2Space X] in
theorem pairing_line_right (t : ℝ) (f g h : C(X, ℝ)) :
    A.pairing f (t • g + h) = t * A.pairing f g + A.pairing f h := by
  rw [pairing_symm, pairing_line_left, A.pairing_symm g f, A.pairing_symm h f]

theorem evolve_line (t : ℝ) (f g : C(X, ℝ)) :
    A.evolve (t • f + g) = t • A.evolve f + A.evolve g := by
  ext x
  exact A.pairing_line_right t (A.T x) f g

theorem partition_log_convex (n : ℕ) :
    (A.partition (n+1))^2 ≤ A.partition n * A.partition (n+2) := by
  apply sq_le_of_quadratic
  intro t
  let i := n / 2
  let j := n - i
  let F (a : ℕ) := t • A.state a + A.state (a+1)
  have h : 0 ≤ A.pairing (F i) (F j) := by
    have hj : j = i ∨ j = i+1 := by unfold j i; omega
    rcases hj with h | h
    · rw [h]
      exact integral_nonneg fun _ => mul_self_nonneg _
    · have he : F j = A.evolve (F i) := by
        rw [h]
        unfold F
        rw [evolve_line, ← state_succ, ← state_succ]
      rw [he]
      exact A.psd (F i)
  unfold F at h
  simp only [pairing_line_left, pairing_line_right, state_pairing,
    show i+j = n by omega, show i+(j+1) = n+1 by omega,
    show i+1+j = n+1 by omega, show i+1+(j+1) = n+2 by omega] at h
  exact h.trans_eq (by ring)

theorem monotone_slope : Monotone (slope A.pressure) := by
  apply monotone_nat_of_le_succ
  intro n
  have he := Real.log_le_log (pow_pos (A.partition_pos (n+1)) 2) (A.partition_log_convex n)
  rw [Real.log_pow, Real.log_mul (A.partition_pos n).ne' (A.partition_pos (n+2)).ne',
    Nat.cast_ofNat] at he
  unfold slope pressure
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
