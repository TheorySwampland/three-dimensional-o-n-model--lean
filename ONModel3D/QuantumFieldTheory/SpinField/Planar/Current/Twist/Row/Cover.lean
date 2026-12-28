module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Touch

/-! Fractional covers of a target control its entrance mass. The
multiplicity is retained so the centers may run over every vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
    {A : Finset V} {B : I → Finset V} {S : Finset I} {q : V → ℝ} {d : ℝ}

theorem touch_cover
    (hc : ∀ x ∈ A, d ≤ ((S.filter fun i => x ∈ B i).card : ℝ))
    (n : ℕ) (x : V) (hq : 0 ≤ q) :
    d * touch R A n x q ≤ ∑ i ∈ S, touch R (B i) n x q := by
  induction n generalizing x q with
  | zero => simp [touch]
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [touch_in R n hx]
      refine (mul_le_mul_of_nonneg_right (hc x hx) (R.M_nonneg _ _)).trans ?_
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun i => x ∈ B i) S) (fun _ _ _ => touch_nonneg R _ _ _ hq))
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (touch_in R n (Finset.mem_filter.mp hi).2 q).ge
    rw [touch_out R n hx]
    have he := step_mono R.base hq
      (F := d • touch R A n) (G := ∑ i ∈ S, touch R (B i) n)
      (fun y r hr _ => by
        simpa only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
          Finset.sum_apply, ContinuousMap.sum_apply] using ih y hr) x
    simp only [map_sum, map_smul, Pi.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_apply, ContinuousMap.sum_apply] at he
    exact he.trans (Finset.sum_le_sum fun i _ => step_touch_le R _ _ _ hq)

theorem hit_cover (hd : 0 ≤ d)
    (hc : ∀ x ∈ A, d ≤ ((S.filter fun i => x ∈ B i).card : ℝ)) (x : V) :
    d * hit R A x ≤ ∑ i ∈ S, hit R (B i) x := by
  rcases hd.eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact Finset.sum_nonneg fun _ _ => hit_nonneg R _ _
  rw [mul_comm, ← le_div_iff₀ h]
  exact ciSup_le fun n => (le_div_iff₀ h).mpr <| by
    rw [mul_comm]
    exact (touch_cover R hc n x zero_le_one).trans
      (Finset.sum_le_sum fun i _ => touch_le_hit R _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
