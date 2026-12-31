module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BadRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Choose the precision of the global selection, the box radius, and
the tilt of the overlap test together. The precision and radius do not
depend on the torus, the path, the field, or the direction tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram.Scalar (badRate badRate_pos)

structure Plan (m B : ℝ) where
  r : ℕ
  δ : ℝ
  t : ℝ
  radius : 1 ≤ r
  precision : 0 < δ
  tilt : 0 < t
  gap : badRate ≤ (t * ((m/4)^2 - 4*δ) - B * (r:ℝ)^2 * (4*t)^2) * (r:ℝ)^3

variable {m B u : ℝ} {n k : ℕ}

theorem plan (hm : 0 < m) (hB : 0 < B) : Nonempty (Plan m B) := by
  let d := (m/4)^2
  let a := d / (64*B)
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (badRate / (a * (d/2)))
  have hr' := (div_pos badRate_pos (by positivity : 0 < a * (d/2))).trans hr
  have h : 1 ≤ r := Nat.cast_pos.mp hr'
  refine ⟨r,d/16,a/(r:ℝ)^2,h,by positivity,by positivity,?_⟩
  have he : 64 * B * a = d := by unfold a; field_simp
  refine ((div_lt_iff₀ (by positivity : 0 < a * (d/2))).mp hr).le.trans_eq ?_
  change _ = (a / (r:ℝ)^2 * (d - 4 * (d/16)) -
    B * (r:ℝ)^2 * (4*(a / (r:ℝ)^2))^2) * (r:ℝ)^3
  rw [← he]
  field_simp
  ring

namespace Plan

variable (Q : Plan m B)

def cost := 8 * Q.t * (((2 * Q.r + 1)^3 : ℕ) : ℝ)

theorem cost_pos : 0 < Q.cost := by
  have := Q.tilt
  unfold cost
  positivity

theorem main_le (hm : 0 < m) (hu : m/2 ≤ u) (hn : k*Q.r^3 ≤ n) :
    -(Q.t * (n * (u/2)^2)) + (4*Q.t * n * Q.δ + B * (Q.r:ℝ)^2 * n * (4*Q.t)^2) ≤
      -badRate * k := by
  let D := Q.t * ((m/4)^2 - 4*Q.δ) - B * (Q.r:ℝ)^2 * (4*Q.t)^2
  have hd : badRate ≤ D * (Q.r:ℝ)^3 := Q.gap
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (badRate_pos.le.trans hd)
    (pow_pos (Nat.cast_pos.mpr Q.radius) _)
  have hn' : (k:ℝ)*Q.r^3 ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show m/4 ≤ u/2 by linarith) 2) (mul_nonneg Q.tilt.le (Nat.cast_nonneg n))
  have he : badRate * k ≤ D * n :=
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k)).trans
      ((show D * (Q.r:ℝ)^3 * k = D * (k * (Q.r:ℝ)^3) by ring).trans_le
        (mul_le_mul_of_nonneg_left hn' hD))
  unfold D at he
  linarith only [h,he]

theorem error_le (hn : n ≤ k * (2*Q.r+1)^3) (u : ℝ) :
    -(Q.t * (n * (u/2)^2)) + 2 * (4*Q.t) * n ≤ Q.cost * k := by
  have ht := Q.tilt
  have hu : (n:ℝ) ≤ k * (((2*Q.r+1)^3 : ℕ) : ℝ) := by exact_mod_cast hn
  refine le_trans (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))) ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(4*Q.t))).trans_eq ?_
  unfold cost
  ring

end Plan

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
