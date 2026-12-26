module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Edge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Law
import Mathlib.Tactic

/-! Comparison of the full one-time radial weight under the local
increase of the moduli. Only the modified edges contribute to the
bound on the logarithm of the density ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem total_le (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
    (hc : Covers G X Y) (hp : Positive p) (hg : Good s L Y p) :
    ∑ e, G.radialCost s p e ≤
      cost G.β * Y.card + ∑ e, G.radialCost s (change G s L X Y p) e := by
  have h (e : E) : G.radialCost s p e ≤
      (if e ∈ Y then cost G.β else 0) + G.radialCost s (change G s L X Y p) e := by
    by_cases he : e ∈ Y
    · rw [ite_eq_left he, add_comm]
      exact radialCost_le G hs hs' hL X hp hg he
    rw [ite_eq_right he, zero_add, radialCost_eq s L hc p he]
  refine (sum_le_sum (s := univ) fun e _ => h e).trans_eq ?_
  rw [sum_add_distrib, sum_ite_mem univ Y (fun _ => cost G.β), univ_inter, sum_const,
    nsmul_eq_mul, mul_comm]

omit [DecidableEq V] [DecidableEq E] in
theorem prefactor_pos (G : Graph N V E) (hs : 0 < s) : 0 < G.prefactor s := by
  have hβ := G.pos
  exact div_pos (by positivity) (LeeYang.partition_pos G.continuous_H)

omit [DecidableEq V] [DecidableEq E] in
theorem rho_pos (G : Graph N V E) (hs : 0 < s) (p : Profile N V E) : 0 < G.rho s p :=
  mul_pos (prefactor_pos G hs) (Real.exp_pos _)

theorem rho_le (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
    (hc : Covers G X Y) (hp : Positive p) (hg : Good s L Y p) :
    G.rho s p ≤ Real.exp (cost G.β * Y.card) * G.rho s (change G s L X Y p) := by
  rw [Stream.Graph.rho, Stream.Graph.rho, mul_left_comm (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (total_le hs hs' hL hc hp hg))
    (prefactor_pos G hs).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
