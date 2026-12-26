module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Expansion

/-! The error for a fixed oscillator character is a finite sum of
averaged displacements. It tends to zero uniformly over the internal
type and the group argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Filter Restriction Model Finset
open scoped Topology

variable {N d : ℕ+} {R : Action N d}

def error (N : ℕ+) (n : ℕ) (a : Occupation) :=
  ∑ i : Index N a, cost (action N a) (basis N a i) n

theorem error_nonneg (N : ℕ+) (n : ℕ) (a : Occupation) : 0 ≤ error N n a :=
  sum_nonneg fun _ _ => cost_nonneg _ _ _

theorem error_bound (N : ℕ+) (n : ℕ) (a : Occupation) :
    error N n a ≤ 2 * (Module.finrank ℂ (polarization N a) : ℝ) := by
  unfold error
  refine (sum_le_sum fun i _ => cost_bound (W := Space N a) (U := action N a)
    (action_continuous (N := N) (a := a)) (action_norm (N := N) (a := a))
    (basis_norm i).le n).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, card N a, mul_comm]

theorem error_zero (N : ℕ+) (a : Occupation) :
    Tendsto (fun n => error N n a) atTop (𝓝 0) := by
  have he (i : Index N a) := cost_zero (W := Space N a) (U := action N a)
    (action_continuous (N := N) (a := a)) (action_norm (N := N) (a := a))
    (basis_norm i).le
  simpa only [error, sum_const_zero] using tendsto_finsetSum univ (fun i _ => he i)

theorem entry_error (hR : IsType R) (g : GroupO N) (n : ℕ)
    {a : Occupation} (i : Index N a) :
    ‖K R g 1 (entry i) - K R g (Smoothing.average (Smoothing.kernel N n) R) (entry i)‖ ≤
      cost (action N a) (basis N a i) n :=
  estimate hR (W := Space N a) (U := action N a)
    (action_continuous (N := N) (a := a)) (action_norm (N := N) (a := a)) g n
    (basis_norm i).le (basis N a i)

theorem character_error (hR : IsType R) (g : GroupO N) (n : ℕ) (a : Occupation) :
    ‖K R g 1 (Fock.character a) -
      K R g (Smoothing.average (Smoothing.kernel N n) R) (Fock.character a)‖ ≤ error N n a := by
  rw [K_character hR, K_character hR, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => entry_error hR g n i)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
