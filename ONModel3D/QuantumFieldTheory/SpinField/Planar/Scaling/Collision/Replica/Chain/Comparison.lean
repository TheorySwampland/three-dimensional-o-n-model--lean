module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Definition

/-! Finite comparison for the chain bound of endpoint/positive.md (2).
A weighted row sum strictly below one on the set of possible arrivals
suffices. It need not be small at the two external labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

variable {I J : Type} [Fintype J] {A D U p : I → ℝ} {K : I → J → ℝ} {next : I → J → I}

/-- Weighted comparison on the finite set reachable in a single jump.
Transitions with zero coefficient impose no condition on their target. -/
theorem le_supersolution_on (S : Finset I)
    (hK : ∀ i j, 0 ≤ K i j) (hc : ∀ i j, K i j ≠ 0 → next i j ∈ S)
    (hp : ∀ i ∈ S, 0 < p i) (hr : ∀ i ∈ S, (∑ j, K i j * p (next i j)) < p i)
    (hD : ∀ i, D i ≤ A i + ∑ j, K i j * D (next i j))
    (hU : ∀ i, A i + ∑ j, K i j * U (next i j) ≤ U i) :
    D ≤ U := by
  have he (i : I) : D i - U i ≤ ∑ j, K i j * (D (next i j) - U (next i j)) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    linarith only [hD i,hU i]
  have hS (i : I) (hi : i ∈ S) : D i ≤ U i := by
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun x => (D x - U x) / p x) ⟨i,hi⟩
    by_contra! h
    let m := (D a - U a) / p a
    have hm : 0 < m := (div_pos (sub_pos.mpr h) (hp i hi)).trans_le (hmax i hi)
    have ht : D a - U a < D a - U a := calc
      _ ≤ ∑ j, K a j * (D (next a j) - U (next a j)) := he a
      _ ≤ m * ∑ j, K a j * p (next a j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne (K a j) 0 with h₀|h₀
        · simp only [h₀,zero_mul,mul_zero,le_refl]
        rw [mul_left_comm m]
        exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (hp _ (hc a j h₀))).mp (hmax _ (hc a j h₀))) (hK _ _)
      _ < m * p a := mul_lt_mul_of_pos_left (hr a ha) hm
      _ = _ := div_mul_cancel₀ _ (hp a ha).ne'
    exact lt_irrefl _ ht
  intro i
  apply sub_nonpos.mp
  refine (he i).trans (Finset.sum_nonpos fun j _ => ?_)
  rcases eq_or_ne (K i j) 0 with h|h
  · rw [h,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hK i j) (sub_nonpos.mpr (hS _ (hc i j h)))

/-- A strict weighted row bound makes any supersolution an upper bound,
without a spectral-radius argument or convergence hypotheses. -/
theorem le_supersolution [Fintype I]
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (∑ j, K i j * p (next i j)) < p i)
    (hD : ∀ i, D i ≤ A i + ∑ j, K i j * D (next i j))
    (hU : ∀ i, A i + ∑ j, K i j * U (next i j) ≤ U i) :
    D ≤ U :=
  le_supersolution_on Finset.univ hK (fun _ _ _ => Finset.mem_univ _)
    (fun i _ => hp i) (fun i _ => hr i) hD hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
