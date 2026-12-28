module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Radial

/-! Domination by the single marked pair in the graph with all couplings doubled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (g : Network V E)
  {x y z : V} {J : E → ℝ} {u : V → ℝ}

private theorem edge_double {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (b : Bool) :
    edge r b ≤ Real.exp t * edge (2 * r) b := by
  cases b
  · change Real.exp (-r) ≤ Real.exp t * Real.exp (-(2 * r))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · refine le_trans ?_ (le_mul_of_one_le_left (edge_nonneg (by positivity) true)
      (Real.one_le_exp_iff.mpr (hr.trans ht)))
    exact sub_le_sub (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by linarith))

theorem partition_le (hJ : 0 ≤ J) (u : V → ℝ) (hu : 0 ≤ u)
    {p q : List (V × V)} (hp : ∀ w, g.Pairs w p → g.Pairs w q) :
    g.partition (g.rates J u) p ≤ g.partition (g.rates J u) q := by
  refine Finset.sum_le_sum fun w _ => ?_
  exact mul_le_mul_of_nonneg_left (number_le (hp w))
    (Finset.prod_nonneg fun e _ => edge_nonneg (g.rates_nonneg hJ hu e) _)

theorem marked_nonneg (hJ : 0 ≤ J) (hu : 0 ≤ u) (x z : V) (p : List (V × V)) :
    0 ≤ g.marked J x z p u :=
  mul_nonneg (hu x) (g.partition_nonneg (g.rates_nonneg hJ hu) _)

theorem marked_double (hJ : 0 ≤ J) (hu : 0 ≤ u) (hu' : ∀ x, u x ≤ 1)
    (x z : V) (p : List (V × V)) :
    g.marked J x z p u ≤ (∏ e, Real.exp (J e)) * g.marked (fun e => 2 * J e) x z [] u := by
  rw [marked, marked, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hu x)
  refine (g.partition_le hJ u hu (p := (x,z) :: p) (q := [(x,z)])
    (fun _ h => pairs_one.mpr (pairs_cons.mp h).1)).trans ?_
  rw [partition, partition, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (g.number_nonneg _ _)
  refine Finset.prod_le_prod₀ (fun e _ => edge_nonneg (g.rates_nonneg hJ hu e) _) fun e _ => ?_
  have he : g.rates J u e ≤ J e :=
    (mul_le_of_le_one_right (mul_nonneg (hJ e) (hu (g.left e))) (hu' (g.right e))).trans
      (mul_le_of_le_one_right (hJ e) (hu' (g.left e)))
  rw [show g.rates (fun e => 2 * J e) u e = 2 * g.rates J u e by unfold rates; ring]
  exact edge_double (g.rates_nonneg hJ hu e) he _

theorem terminal (J : E → ℝ) (u : V → ℝ) (x : V) :
    g.marked J x x [] u = u x * g.partition (g.rates J u) [] := by
  simp only [marked, partition, number, Pairs, Linked.refl, List.not_mem_nil,
    false_implies, implies_true, true_and, ↓reduceIte]

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
