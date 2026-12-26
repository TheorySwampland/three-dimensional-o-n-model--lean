module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Velocity

/-! The stabilizer of the zeroth axis uses just the rotations in
the remaining coordinates. A bound on their second derivatives
controls the difference between the two Casimir sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

variable {i j : Fin N} {K t : ℝ}

def Stable (hR : IsType R) (C : ℝ) (v : Carrier d) : Prop :=
  ∑ i ∈ Ioi (0 : Fin N), ∑ j ∈ Ioi i, ‖Casimir.D hR i j (Casimir.D hR i j v)‖ ≤ C * ‖v‖

theorem stable_of_bound (hR : IsType R) (x : Carrier d)
    (h : ∀ i j : Fin N, 0 < i → i < j →
      ‖Casimir.D hR i j (Casimir.D hR i j x)‖ ≤ C * ‖x‖) (hC : 0 ≤ C) :
    Stable hR ((N.val:ℝ)^2 * C) x := by
  have hb (i : Fin N) : ((Ioi i).card:ℝ) ≤ (N.val:ℝ) := by
    exact_mod_cast (card_le_univ (Ioi i)).trans_eq (Fintype.card_fin N.val)
  unfold Stable
  calc
    _ ≤ ∑ _i ∈ Ioi (0 : Fin N), N.val * (C * ‖x‖) := by
      refine sum_le_sum fun i hi => ?_
      refine (sum_le_card_nsmul _ _ _ fun j hj => h i j (mem_Ioi.mp hi) (mem_Ioi.mp hj)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    _ ≤ N.val * (N.val * (C * ‖x‖)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    _ = _ := by rw [sq, mul_assoc, mul_assoc]

theorem right_deriv (hR : IsType R) (h : i ≠ j) (x : Carrier d) (s : ℝ) :
    HasDerivAt (fun t => R (Casimir.rot h t) x) (R (Casimir.rot h s) (Casimir.D hR i j x)) s := by
  let L : Op d →L[ℝ] Carrier d :=
    (ContinuousLinearMap.apply ℂ (Carrier d) x).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt s (act_deriv hR h s)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
