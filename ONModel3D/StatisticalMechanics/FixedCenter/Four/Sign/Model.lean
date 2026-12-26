module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Current
import Mathlib.Tactic

/-! Apply the switch to sites with fixed nonnegative amplitudes. The
source has the prescribed second endpoint and the ghost of the field. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Finset ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

structure Model (I V E : Type) where
  graph : Graph V E
  site : I → V
  ghost : V
  amp : I → ℝ
  nonneg : ∀ i, 0 ≤ amp i
  bound : ∀ i, amp i ≤ 1

namespace Model

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (d : Model I V E)

def p (i : I) : ℝ := d.amp i * two d.graph (d.site i) d.ghost

def q (i k : I) : ℝ := d.amp i * d.amp k * two d.graph (d.site i) (d.site k)

def sourceMass (j : I) (z : Double E) : ℝ := d.amp j * mass d.graph (d.site j) d.ghost z

def visit (j i : I) (z : Double E) : ℝ := d.amp i ^ 2 * link d.graph (d.site j) (d.site i) z

theorem p_nonneg (i : I) : 0 ≤ d.p i := mul_nonneg (d.nonneg i) (two_nonneg _ _ _)

theorem q_nonneg (i k : I) : 0 ≤ d.q i k :=
  mul_nonneg (mul_nonneg (d.nonneg _) (d.nonneg _)) (two_nonneg _ _ _)

theorem p_le_one (i : I) : d.p i ≤ 1 :=
  (mul_le_of_le_one_left (two_nonneg _ _ _) (d.bound _)).trans (two_le_one _ _ _)

theorem q_le_one (i k : I) : d.q i k ≤ 1 :=
  (mul_le_of_le_one_right (mul_nonneg (d.nonneg _) (d.nonneg _)) (two_le_one _ _ _)).trans
    ((mul_le_of_le_one_left (d.nonneg _) (d.bound _)).trans (d.bound _))

theorem q_comm (i k : I) : d.q i k = d.q k i := by rw [q, q, two_comm, mul_comm (d.amp i)]

theorem q_triangle (i k j : I) : d.q i j * d.q k j ≤ d.q i k := by
  rw [q, q, q, two_comm _ (d.site k) (d.site j)]
  calc
    _ = d.amp i * d.amp k * (d.amp j ^ 2 *
        (two d.graph (d.site i) (d.site j) * two d.graph (d.site j) (d.site k))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (d.nonneg _) (d.nonneg _))
      exact (mul_le_of_le_one_left (mul_nonneg (two_nonneg _ _ _) (two_nonneg _ _ _))
        (pow_le_one₀ (d.nonneg _) (d.bound _))).trans (two_trans _ _ _ _)

theorem sourceMass_nonneg (j : I) (z : Double E) : 0 ≤ d.sourceMass j z :=
  mul_nonneg (d.nonneg _) (mass_nonneg _ _ _ _)

theorem sum_sourceMass (j : I) : ∑ z, d.sourceMass j z = d.p j := by
  simp only [sourceMass, ← Finset.mul_sum, sum_mass, p]

theorem sum_visit (j i : I) : ∑ z, d.sourceMass j z * d.visit j i z = d.p i * d.q i j := by
  simp only [sourceMass, visit, mul_mul_mul_comm (d.amp j) _ (d.amp i ^ 2),
    ← Finset.mul_sum, sum_link, p, q]
  rw [two_comm _ (d.site j) (d.site i)]
  ring

theorem visit_le_one (j i : I) (z : Double E) : d.visit j i z ≤ 1 :=
  (mul_le_of_le_one_right (sq_nonneg _) (link_le_one _ _ _ _)).trans
    (pow_le_one₀ (d.nonneg _) (d.bound _))

theorem p_mul_q_le (i j : I) : d.p i * d.q i j ≤ d.p j := by
  rw [← sum_visit, ← sum_sourceMass]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (d.sourceMass_nonneg _ _) (d.visit_le_one _ _ _)

theorem sum_joint (j i k : I) :
    ∑ z, d.sourceMass j z * (d.visit j i z * d.visit j k z) ≤
      d.q i k * (d.q i k * d.p j + d.q i j * d.p k + d.q k j * d.p i) := by
  let C := d.amp j * d.amp i ^ 2 * d.amp k ^ 2
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (d.nonneg _) (sq_nonneg _)) (sq_nonneg _)
  calc
    _ ≤ C * ∑ z, mass d.graph (d.site j) d.ghost z *
        link d.graph (d.site i) (d.site k) z := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (link_mul_le d.graph (d.site j) (d.site i) (d.site k) z) (mass_nonneg _ _ _ _)) hC)
      unfold C sourceMass visit
      ring
    _ = C * (two d.graph (d.site i) (d.site k) *
        four d.graph (d.site i) (d.site k) (d.site j) d.ghost) := by rw [sum_cross]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (four_le d.graph (d.site i) (d.site k) (d.site j) d.ghost) (two_nonneg _ _ _)) hC).trans_eq ?_
      unfold C p q
      ring

theorem sum_joint_le (j i k : I) (hi : d.p i ≤ 4 * d.p k) (hk : d.p k ≤ 4 * d.p i) :
    ∑ z, d.sourceMass j z * (d.visit j i z * d.visit j k z) ≤ 9 * d.p j * d.q i k := by
  refine (d.sum_joint j i k).trans ?_
  rw [mul_comm (9 * _)]
  apply mul_le_mul_of_nonneg_left _ (d.q_nonneg _ _)
  have h1 := mul_le_of_le_one_left (d.p_nonneg j) (d.q_le_one i k)
  have h2 := mul_le_mul_of_nonneg_left hk (d.q_nonneg i j)
  have h3 := mul_le_mul_of_nonneg_left hi (d.q_nonneg k j)
  linarith only [h1, h2, h3, d.p_mul_q_le i j, d.p_mul_q_le k j]

end Model
end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
