module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Sign

/-! Discrete time regularity without a spectral parametrization.
The squared distance between two propagated vectors is controlled
by the loss of their squared norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

open scoped InnerProductSpace

def evolve (n : ℕ) (x : State) := (heat ^ n) x

theorem initial (x : State) : evolve 0 x = x := by simp [evolve]

theorem add (n k : ℕ) (x : State) : evolve (n+k) x = evolve k (evolve n x) := by
  rw [evolve,Nat.add_comm,pow_add]
  rfl

theorem step_left (n : ℕ) (x : State) : evolve (n+1) x = heat (evolve n x) := by
  simp only [evolve,pow_succ']
  rfl

theorem step_right (n : ℕ) (x : State) : evolve (n+1) x = evolve n (heat x) := by
  simp only [evolve,pow_succ]
  rfl

theorem step_norm (x : State) : ‖heat x‖ ≤ ‖x‖ :=
  (heat.le_of_opNorm_le contraction _).trans_eq (one_mul _)

theorem lower_square (x : State) : ‖heat x‖ ^ 2 ≤ ⟪heat x,x⟫_ℝ := by
  have h := nonneg (x - heat x)
  have hs : ⟪heat (heat x),x⟫_ℝ = ⟪heat x,heat x⟫_ℝ := symmetric _ _
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs,real_inner_self_eq_norm_sq] at h
  have hb := (real_inner_le_norm (heat (heat x)) (heat x)).trans
    (mul_le_mul_of_nonneg_right (step_norm (heat x)) (norm_nonneg _))
  linarith only [h,hb]

theorem lower (n : ℕ) (x : State) : ‖evolve n x‖ ^ 2 ≤ ⟪evolve n x,x⟫_ℝ := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rw [initial,real_inner_self_eq_norm_sq]
  | one => simpa only [evolve,pow_one] using lower_square x
  | more n ih _ =>
    rw [step_left,step_right]
    refine (pow_le_pow_left₀ (norm_nonneg _) (step_norm _) 2).trans ((ih (heat x)).trans_eq ?_)
    exact (symmetric _ _).symm

theorem loss (n : ℕ) (x : State) :
    dist x (evolve n x) ^ 2 ≤ ‖x‖ ^ 2 - ‖evolve n x‖ ^ 2 := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_comm (evolve n x) x]
  linarith only [lower n x]

def drop (n : ℕ) (x : State) := ‖evolve n x‖ ^ 2 - ‖evolve (n+1) x‖ ^ 2

theorem decreases (x : State) : Antitone fun n => drop n x := by
  refine antitone_nat_of_succ_le fun n => ?_
  let y := evolve n x
  have hs : ⟪heat (heat y),y⟫_ℝ = ⟪heat y,heat y⟫_ℝ := symmetric _ _
  have h := sq_nonneg ‖heat (heat y)-y‖
  rw [norm_sub_sq_real,hs,real_inner_self_eq_norm_sq] at h
  unfold drop
  rw [step_left (n+1),step_left n]
  change ‖heat y‖^2 - ‖heat (heat y)‖^2 ≤ ‖y‖^2 - ‖heat y‖^2
  linarith only [h]

theorem single (n : ℕ) (x : State) :
    ((n:ℝ)+1) * drop n x ≤ ‖x‖^2 - ‖evolve (n+1) x‖^2 := by
  induction n with
  | zero => simp [drop,initial]
  | succ n ih =>
    have h := (mul_le_mul_of_nonneg_left (decreases x (Nat.le_succ n))
      (show 0 ≤ (n:ℝ)+1 by positivity)).trans ih
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (add_le_add_left h _).trans_eq ?_
    unfold drop
    ring

theorem several (n k : ℕ) (x : State) :
    ‖evolve n x‖^2 - ‖evolve (n+k) x‖^2 ≤ (k:ℝ) * drop n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := add_le_add ih (decreases x (Nat.le_add_right n k))
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    refine le_trans (le_of_eq ?_) h
    unfold drop
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane
end
