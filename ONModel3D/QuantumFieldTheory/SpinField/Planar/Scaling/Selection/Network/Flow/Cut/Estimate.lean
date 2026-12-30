module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power estimates from a bounded family of low tests and two gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three estimates at one law. The tests have not been projected.
The second gap applies on the even subspace. -/
structure Estimate (T : E →L[ℝ] E) (v : E) (P : Submodule ℝ E) (f : ι → E)
    (q θ θe L C : ℝ) : Prop where
  high : ∀ u (a : ℝ), 0 ≤ a → (∀ m : ℕ, ∀ i, |⟪f i,(T^m) u⟫_ℝ| ≤ L*a) →
    ∀ m : ℕ, ‖(T^m) u‖ ≤ C * (a + q^m * ‖u‖)
  gap : ∀ u, ⟪v,u⟫_ℝ = 0 → ∀ m : ℕ, ‖(T^m) u‖ ≤ θ^m * ‖u‖
  even : ∀ u ∈ P, ⟪v,u⟫_ℝ = 0 → ∀ m : ℕ, ‖(T^m) u‖ ≤ θe^m * ‖u‖

section

variable {T : E →L[ℝ] E} {v u : E} {q θ C Y a : ℝ}

theorem gap_power (hs : Symmetric T) (hv : T v = v) (P : Submodule ℝ E)
    (hp : ∀ x ∈ P, T x ∈ P) (hθ : 0 ≤ θ)
    (ht : ∀ x ∈ P, ⟪v,x⟫_ℝ = 0 → ‖T x‖ ≤ θ * ‖x‖)
    (hu : u ∈ P) (hz : ⟪v,u⟫_ℝ = 0) (m : ℕ) : ‖(T^m) u‖ ≤ θ^m * ‖u‖ := by
  induction m generalizing u with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
  | succ m ih =>
    have h₁ : ⟪v,T u⟫_ℝ = 0 := by rw [← hs,hv,hz]
    rw [pow_succ,pow_succ,mul_assoc]
    exact (ih (hp _ hu) h₁).trans (mul_le_mul_of_nonneg_left (ht _ hu hz) (pow_nonneg hθ m))

theorem high_power (hq : 0 ≤ q) (hc : 1 ≤ C) (hy : Y + q*C ≤ C) (ha : 0 ≤ a)
    (ht : ∀ n : ℕ, ‖T ((T^n) u)‖ ≤ Y*a + q * ‖(T^n) u‖) (m : ℕ) :
    ‖(T^m) u‖ ≤ C * (a + q^m * ‖u‖) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    exact (le_add_of_nonneg_left ha).trans
      (le_mul_of_one_le_left (add_nonneg ha (norm_nonneg u)) hc)
  | succ m ih =>
    rw [pow_succ',pow_succ']
    refine (ht m).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hy ha]

end

variable [Fintype ι]

def probe (f : ι → E) : E →L[ℝ] ι → ℝ :=
  ContinuousLinearMap.pi fun i => innerSL ℝ (f i)

theorem probe_le {f : ι → E} {u : E} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ i, |⟪f i,u⟫_ℝ| ≤ L) : ‖probe f u‖ ≤ L :=
  (pi_norm_le_iff_of_nonneg hl).mpr fun i => (Real.norm_eq_abs _).trans_le (h i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
