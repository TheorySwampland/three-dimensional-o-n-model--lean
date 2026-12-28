module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Root

/-! If large charge weights do not gain a fixed factor, their
one-sided comparison makes all weights on a long interval comparable.
Each disjoint annulus of four dyadic steps contributes a comparable
mass. The total charge mass at the endpoint then exceeds its
local weight by a factor proportional to the interval length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)

variable {ν : State} {M : ℝ}

theorem weight_step (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    volumeWeight ν (i+4) ≤ 4096 * (Charge.mass ν (2^(i+4)) - Charge.mass ν (2^i)) := by
  have h := charge_shell hν (show 1 ≤ (2:ℕ)^i from one_le_pow₀ one_le_two)
  rw [show (16 : ℕ)*2^i = 2^(i+4) by ring,Nat.cast_pow,Nat.cast_two] at h
  rw [volumeWeight,pow_add (2:ℝ)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem accumulate (hν : IsFreeBoundaryState betaChi ν)
    (hM : 0 < M) (i n : ℕ) {W : ℝ}
    (h : ∀ j : ℕ, i ≤ j → j ≤ i + 4*n → W ≤ 2*M*volumeWeight ν j) :
    (n:ℝ)*W ≤ 8192*M*(Charge.mass ν (2^(i+4*n)) - Charge.mass ν (2^i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := ih (fun j hj hj' => h j hj (by omega))
    have ht := (h (i+4*n+4) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (weight_step hν (i+4*n)) (by positivity))
    rw [Nat.cast_succ,show i+4*(n+1) = i+4*n+4 by omega]
    linarith only [ht,hs]

theorem long_interval (hν : IsFreeBoundaryState betaChi ν)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * Charge.mass ν (2^j) ≤ volumeWeight ν j)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ n : ℕ,
      let j := u n + 4*(n+1)
      ((n:ℝ)+1) * volumeWeight ν j ≤
        8192*M*(Charge.mass ν (2^j) - Charge.mass ν (2^(u n))) ∧
      ∀ i : ℕ, u n ≤ i → i ≤ j →
        volumeWeight ν i ≤ M*volumeWeight ν j ∧ volumeWeight ν j ≤ 2*M*volumeWeight ν i := by
  obtain ⟨v,hv,he⟩ := plateau hν h hw
  let f (n : ℕ) := 4*n+3
  have ht : Tendsto f atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => show n ≤ 4*n+3 by omega) tendsto_id
  refine ⟨v ∘ f,hv.comp ht,fun n => ?_⟩
  have h' := he (f n)
  rw [show f n+1 = 4*(n+1) by unfold f; omega] at h'
  refine ⟨?_,h'⟩
  simpa only [Nat.cast_succ,Function.comp_apply] using accumulate hν hM (v (f n)) (n+1)
    (W := volumeWeight ν (v (f n)+4*(n+1))) (fun i hi hj => (h' i hi hj).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
