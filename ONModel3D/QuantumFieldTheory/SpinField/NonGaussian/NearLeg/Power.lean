module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iteration for separated weighted marks. The terminal bound retains
the coefficient B linearly, regardless of the number of grid levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {Ω : Type*} {A : Finset Site} {m L R : ℕ} {B ρ C : ℝ} {o : Site}
  {w : Site → Ω → ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ}

theorem Scale.cube_power (s : Scale m ρ L C) (hm : 0 < m) (hB : 0 ≤ B)
    (hW : Monotone W) (h : Marked W w A m R ρ B)
    (n : ℕ) (hn : ∀ j < n, L^j ≤ R) (hA : A ⊆ cube o (3 * L^n)) :
    W ((∑ x ∈ A, w x)^m) ≤ C * B * ((L^n : ℕ) : ℝ)^((3-ρ)*m) := by
  induction n generalizing o A with
  | zero =>
    rw [pow_zero] at hA ⊢
    rw [Nat.cast_one,Real.one_rpow,mul_one]
    rw [Nat.mul_one] at hA
    refine (h.base hW hm hB hA).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.base hB
  | succ n ih =>
    rw [pow_succ'] at hA ⊢
    have hl := Nat.one_le_pow n L (lt_of_lt_of_le (by decide) s.two)
    rw [Nat.cast_mul]
    refine (h.step hW hB hl (hn n (by omega)) hA ?_).trans
      (s.step (by exact_mod_cast hl : 0 < ((L^n : ℕ) : ℝ)) hB)
    intro i
    exact ih (o := corner o (L^n) i)
      (h.mono Finset.inter_subset_left) (fun j hj => hn j (by omega)) Finset.inter_subset_right

/-- The grid containing A can exceed the cutoff. Its children only
require separated moments at lengths at most R. -/
theorem Scale.box_power (s : Scale m ρ L C) (hm : 0 < m) (hB : 0 ≤ B)
    (hW : Monotone W) (h : Marked W w A m R ρ B)
    (hR : 0 < R) (hA : A ⊆ box R) :
    W ((∑ x ∈ A, w x)^m) ≤
      (C * (L : ℝ)^((3-ρ)*m)) * B * (R:ℝ)^((3-ρ)*m) := by
  let n := Nat.log L R
  have hL : 1 < L := s.two
  have hle : L^n ≤ R := Nat.pow_log_le_self _ hR.ne'
  have hlt : R < L^(n+1) := Nat.lt_pow_succ_log_self hL _
  have hn (j : ℕ) (hj : j < n + 1) : L^j ≤ R :=
    (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : j ≤ n)).trans hle
  have hsub : A ⊆ cube (fun _ => -(R:ℤ)) (3 * L^(n+1)) := by
    intro x hx
    refine mem_cube.mpr fun i => ?_
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hA hx) i)
    omega
  refine (s.cube_power hm hB hW h (n+1) hn hsub).trans ?_
  have he : 0 ≤ (3-ρ) * (m : ℝ) := le_trans (by norm_num) s.gain.le
  have hc := s.pos
  rw [pow_succ',Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  have hu := Real.rpow_le_rpow (by positivity : 0 ≤ ((L^n : ℕ) : ℝ))
    (by exact_mod_cast hle : ((L^n : ℕ) : ℝ) ≤ R) he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (L:ℝ)^((3-ρ)*m))) (by positivity : 0 ≤ C*B)).trans_eq ?_
  ring

/-- The choice of constant is uniform over the region, the weights and
the positive linear functional, including unnormalized mixtures. -/
theorem marked_power (hm : 0 < m) (hg : 3 < (3-ρ) * (m : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Finset Site} {R : ℕ} {B : ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ} {w : Site → Ω → ℝ},
      0 < R → A ⊆ box R → 0 ≤ B → Monotone W → Marked W w A m R ρ B →
      W ((∑ x ∈ A, w x)^m) ≤ K * B * (R:ℝ)^((3-ρ)*m) := by
  obtain ⟨L,C,s⟩ := exists_scale hg
  have hC := s.pos
  have hL : 0 < L := lt_of_lt_of_le (by decide) s.two
  exact ⟨C * (L:ℝ)^((3-ρ)*m), by positivity,
    fun hr ha hb hw h => s.box_power hm hb hw h hr ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
