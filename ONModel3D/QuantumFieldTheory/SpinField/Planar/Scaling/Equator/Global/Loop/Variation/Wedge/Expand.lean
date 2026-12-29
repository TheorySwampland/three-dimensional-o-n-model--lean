module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Iteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The number of times to enlarge a centered interval is fixed
before invoking the estimate on the arms. Only the final interval
and its predecessors need the coarse upper bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

theorem finite_iteration {C A : ℝ} (hc : 0 ≤ C) (ha : 0 < A) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ D : ℝ, 0 ≤ D ∧
      ∀ V : ℝ, 0 ≤ V → ∀ f : ℕ → ℝ, (∀ n ≤ N, f n ≤ ((n:ℝ)+1) * (A*V)) →
      (∀ n < N, f n ≤ ((n:ℝ)+1) * (A*(K+ε*V)) + C*(f (n+1)-f n)) →
      f 0 ≤ D + (1/4)*V := by
  obtain ⟨N,ε,hε,hi⟩ := iterate hc (show 0 < 4*A by positivity)
  refine ⟨N,ε,hε,fun K hK => ?_⟩
  obtain ⟨D,hD,hd⟩ := hi (A*K) (by positivity)
  refine ⟨D,hD,fun V hV f h₁ h₂ => ?_⟩
  let g (n : ℕ) := f (min n N)
  have hb (n : ℕ) : g n ≤ ((n:ℝ)+1)*(A*V) :=
    (h₁ _ (min_le_right ..)).trans (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (min_le_left ..)) le_rfl) (by positivity))
  have hp (n : ℕ) (hn : n < N) : g n ≤ ((n:ℝ)+1)*(A*K+ε*(A*V))+C*(g (n+1)-g n) := by
    unfold g
    rw [min_eq_left hn.le, min_eq_left hn,
      show A*K+ε*(A*V) = A*(K+ε*V) by ring]
    exact h₂ n hn
  have he := hd (A*V) (by positivity) g hb hp
  unfold g at he
  rw [min_eq_left (Nat.zero_le N), show A*V/(4*A) = (1/4)*V by field_simp] at he
  exact he

theorem outer_index (r : ℝ) (k m : ℕ) :
    r/2^(k+1) * 2^(2*k+m+2) = r * 2^(k+m+1) := by
  rw [show 2*k+m+2 = (k+1)+(k+m+1) by omega, pow_add _ (k+1) (k+m+1),
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem upper_index (r : ℝ) (k : ℕ) :
    r/2^k * 2^(2*k+1) = r * 2^(k+1) := by
  rw [show 2*k+1 = k+(k+1) by omega, pow_add _ k (k+1), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

theorem width (m n : ℕ) :
    ((2*((m+1)*n)+m+2 : ℕ):ℝ)+1 ≤ ((n:ℝ)+1)*(2*m+3) := by
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
