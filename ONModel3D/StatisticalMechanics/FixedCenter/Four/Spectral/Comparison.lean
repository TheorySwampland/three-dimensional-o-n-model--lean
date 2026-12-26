module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Rows
import Mathlib.Tactic

/-! Lifting a lattice bound to a signal plus uncorrelated noise and a
residual. The uncorrelated part is paid per row. The residual is paid
once by its total squared length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
variable {Ω : Type} [TopologicalSpace Ω] (E : Expectation Ω)
  {k R : ℕ} {L e : ℝ}
local notation "Λ" => DyadicTorus k

theorem Bound.mono {K : Matrix T T ℝ} (h : Bound K L e) {L' e' : ℝ}
    (hL : L ≤ L') (he : e ≤ e') : Bound K L' e' :=
  fun Q hQ => (h Q hQ).trans
    (add_le_add (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) he)

theorem residual_le (hR : 0 < R) {Z : Λ → Ω → ℝ} (hz : ∀ x, Continuous (Z x))
    (he : ∀ ω, ∑ x, Z x ω ^ 2 ≤ e) {Q : I → Λ → ℝ} (hQ : Contract Q) :
    test (high R (gram E Z)) Q ≤ 4 * e := by
  rw [high_square R E hz]
  have hc (i : I) : Continuous (fun ω => (∑ x, rows R Q i x * Z x ω)^2) :=
    (continuous_finsetSum _ fun x _ => (hz x).const_mul _).pow 2
  rw [← E.sum _ hc]
  exact E.le_const (continuous_finsetSum _ fun i _ => hc i) fun ω =>
    (hQ.rows_norm hR (fun x => Z x ω)).trans
      (mul_le_mul_of_nonneg_left (he ω) (by norm_num))

theorem diagonal_le (hR : 0 < R) {Z : Λ → Ω → ℝ}
    (hd : ∀ x, gram E Z x x ≤ 4) (ho : ∀ x y, x ≠ y → gram E Z x y = 0)
    {Q : I → Λ → ℝ} (hQ : Contract Q) :
    test (high R (gram E Z)) Q ≤ 16 * Fintype.card I := by
  rw [test_high, test]
  have hv (i : I) : (∑ x, ∑ y, rows R Q i x * rows R Q i y * gram E Z x y) ≤ 16 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hQ.rows_square hR i)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _), ← sq, mul_comm]
    · exact mul_le_mul_of_nonneg_right (hd x) (sq_nonneg _)
    · intro y _ hy
      rw [ho x y hy.symm, mul_zero]
  exact (Finset.sum_le_sum fun i _ => hv i).trans_eq (by simp [mul_comm])

theorem split_square {W X Z Y : T → Ω → ℝ}
    (hW : ∀ x, Continuous (W x)) (hX : ∀ x, Continuous (X x))
    (hZ : ∀ x, Continuous (Z x)) (hY : ∀ x, Continuous (Y x))
    {c : ℝ} (hs : ∀ x ω, W x ω = c * X x ω + Z x ω + Y x ω) (q : T → ℝ) :
    E (fun ω => (∑ x, q x * W x ω)^2) ≤
      3*c^2 * E (fun ω => (∑ x, q x * X x ω)^2) +
      3 * E (fun ω => (∑ x, q x * Z x ω)^2) +
      3 * E (fun ω => (∑ x, q x * Y x ω)^2) := by
  let f (A : T → Ω → ℝ) (ω : Ω) := ∑ x, q x * A x ω
  have hf {A : T → Ω → ℝ} (ha : ∀ x, Continuous (A x)) : Continuous (f A) :=
    continuous_finsetSum _ fun x _ => (ha x).const_mul _
  have he (ω : Ω) : f W ω = c * f X ω + f Z ω + f Y ω := by
    simp only [f, hs, mul_add, Finset.sum_add_distrib, mul_left_comm (q _) c, ← Finset.mul_sum]
  have hv (ω : Ω) : f W ω ^ 2 ≤
      3*c^2 * (f X ω)^2 + 3 * (f Z ω)^2 + 3 * (f Y ω)^2 := by
    rw [he]
    nlinarith only [sq_nonneg (c * f X ω - f Z ω), sq_nonneg (f Z ω - f Y ω),
      sq_nonneg (c * f X ω - f Y ω)]
  have hx := ((hf hX).pow 2).const_mul (3*c^2)
  have hz := ((hf hZ).pow 2).const_mul 3
  have hy := ((hf hY).pow 2).const_mul 3
  have ha := E.mono ((hf hW).pow 2) ((hx.add hz).add hy) hv
  erw [E.add (hx.add hz) hy, E.add hx hz, E.mul _ ((hf hX).pow 2),
    E.mul _ ((hf hZ).pow 2), E.mul _ ((hf hY).pow 2)] at ha
  exact ha

theorem transfer (hR : 0 < R) {W X Z Y : Λ → Ω → ℝ}
    (hW : ∀ x, Continuous (W x)) (hX : ∀ x, Continuous (X x))
    (hZ : ∀ x, Continuous (Z x)) (hY : ∀ x, Continuous (Y x))
    {c : ℝ} (hs : ∀ x ω, W x ω = c * X x ω + Z x ω + Y x ω)
    (hd : ∀ x, gram E Z x x ≤ 4) (ho : ∀ x y, x ≠ y → gram E Z x y = 0)
    {A : ℝ} (ha : ∀ ω, ∑ x, Y x ω ^ 2 ≤ A)
    (hb : Bound (high R (gram E X)) L e) :
    Bound (high R (gram E W)) (3*c^2 * L + 48) (3*c^2 * e + 12*A) := by
  intro I _ Q hQ
  have hl := hb Q hQ
  have hu := diagonal_le E hR hd ho hQ
  have hv := residual_le E hR hY ha hQ
  rw [high_square R E hX] at hl
  rw [high_square R E hZ] at hu
  rw [high_square R E hY] at hv
  rw [high_square R E hW]
  refine (Finset.sum_le_sum fun i _ => split_square E hW hX hZ hY hs (rows R Q i)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg c), hu, hv]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
