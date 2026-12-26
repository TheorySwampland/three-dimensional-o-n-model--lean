module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Order

/-! Iterating a subsolution up to any finite number of jumps. The remainder
tends to zero by the bridge factorial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open Filter
open scoped Topology
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Bridge.Sector

namespace Transfer

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (g : Bridge.Graph V E)
  {F G : V → Reading V}

theorem paths_tail {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x q, 0 ≤ q → q ≤ 1 → G x q ≤ C)
    (h : ∀ x q, 0 ≤ q → q ≤ 1 → G x q ≤ F x q + step g G x q)
    (n : ℕ) (x : V) {q : V → ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    G x q ≤ paths g n F x q + tailBound g C n q := by
  induction n generalizing x q with
  | zero => simpa using hb x q hq hq'
  | succ n ih =>
    let R : Reading V := ⟨tailBound g C n, continuous_tailBound g C n⟩
    have hs : step g G x q ≤ step g (paths g n F + fun _ => R) x q :=
      step_mono g hq (fun y r hr hr' => ih y hr (hr'.trans hq')) x
    rw [map_add, Pi.add_apply, ContinuousMap.add_apply] at hs
    rw [paths_succ, Pi.add_apply, ContinuousMap.add_apply, add_assoc]
    refine (h x q hq hq').trans (add_le_add le_rfl (hs.trans (add_le_add le_rfl ?_)))
    rw [step_eval]
    exact tailBound_step g hC n hq x

/-- Remove the uncompleted paths by the finite-graph factorial bound. -/
theorem propagate (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x q, 0 ≤ q → q ≤ 1 → G x q ≤ F x q + step g G x q)
    {M : ℝ} (hu : ∀ n, out f (paths g n F) 1 ≤ M) :
    out f G 1 ≤ M := by
  have hc : Continuous fun q => ∑ x, |G x q| :=
    continuous_finsetSum _ fun x _ => (G x).continuous.abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := (1 : V → ℝ))).bddAbove_image hc.continuousOn
  have hb (x : V) (q : V → ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : G x q ≤ max C 0 :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun y => |G y q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)).trans
        ((hC ⟨q, ⟨hq, hq'⟩, rfl⟩).trans (le_max_left _ _)))
  have ht : Tendsto (fun n => M + (∑ x, f x) * tailBound g (max C 0) n 1) atTop (𝓝 M) := by
    simpa using (tendsto_tailBound g (max C 0) 1).const_mul (∑ x, f x) |>.const_add M
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => ?_
  refine le_trans ?_ (add_le_add (hu n) le_rfl)
  rw [out_apply, out_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (paths_tail g (le_max_right _ _) hb h n x zero_le_one le_rfl) (hf x)

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
