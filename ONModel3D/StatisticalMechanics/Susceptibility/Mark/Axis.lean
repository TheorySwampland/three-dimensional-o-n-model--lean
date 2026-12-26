module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Cubic

/-! For a repeated profile the global rotation counts the ways to move two
of its legs onto a fresh axis. These ratios reduce the sixth moments to
products with two legs on each of the three axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triple

open MvPolynomial
open FixedCenter.Large.Projection
open Stiffness.Slab (relabel_apply)
open LeeYang (projection)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Triple N V E)
  {a b : Fin N}

/-- The two extra legs may be paired in n+1 ways. -/
theorem ratio (hab : a ≠ b) (ha : ∀ x, G.w x a = 0) (hb : ∀ x, G.w x b = 0)
    {p : Poly V N} (hp : turn b a p = 0) (P : V → ℝ) (n : ℕ) :
    G.avg (leg a P ^ (n+2) * p) =
      ((n:ℝ)+1) * G.avg (leg a P ^ n * leg b P ^ 2 * p) := by
  have h := ward_free (u := G.u) (v := G.v) (J := G.J) hab.symm hb ha
    (leg a P ^ (n+1) * leg b P * p)
  have he : turn b a (leg a P ^ (n+1) * leg b P * p) =
      C ((n:ℝ)+1) * (leg a P ^ n * leg b P ^ 2 * p) - leg a P ^ (n+2) * p := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hp,
      turn_leg_left hab.symm, turn_leg_right, Nat.add_sub_cancel, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [he, map_sub, sub_eq_zero, expect_C_mul] at h
  exact h.symm

theorem swap_power (ha : ∀ x, G.w x a = 0) (hb : ∀ x, G.w x b = 0)
    (P : V → ℝ) (n : ℕ) : G.avg (leg a P ^ n) = G.avg (leg b P ^ n) := by
  refine G.swap ha hb fun σ => ?_
  simp only [ev_pow, ev_leg, projection, relabel_apply, Equiv.swap_apply_left]

theorem swap_mixed (ha : ∀ x, G.w x a = 0) (hb : ∀ x, G.w x b = 0)
    (c d : Fin N) (P Q : V → ℝ) :
    G.avg (leg c P ^ 4 * leg d Q ^ 2) =
      G.avg (leg (Equiv.swap a b c) P ^ 4 * leg (Equiv.swap a b d) Q ^ 2) := by
  refine G.swap ha hb fun σ => ?_
  simp only [ev_mul, ev_pow, ev_leg, projection, relabel_apply]

def mixed (P Q : V → ℝ) := G.form (square P) (square P) (square Q)

theorem four_jl (P Q : V → ℝ) :
    G.avg (leg G.j P ^ 4 * leg G.l Q ^ 2) = 3 * G.mixed P Q := by
  have hp : turn G.k G.j (leg G.l Q ^ 2) = 0 := by
    simp [turn_leg_other G.kl.symm G.jl.symm]
  have h := G.ratio G.jk G.hj G.hk hp P 2
  norm_num at h
  exact h

theorem four_jk (P Q : V → ℝ) :
    G.avg (leg G.j P ^ 4 * leg G.k Q ^ 2) = 3 * G.mixed P Q := by
  rw [G.swap_mixed G.hk G.hl, Equiv.swap_apply_of_ne_of_ne G.jk G.jl,
    Equiv.swap_apply_left, G.four_jl]

theorem four_kj (P Q : V → ℝ) :
    G.avg (leg G.k P ^ 4 * leg G.j Q ^ 2) = 3 * G.mixed P Q := by
  rw [G.swap_mixed G.hk G.hj, Equiv.swap_apply_left, Equiv.swap_apply_right, G.four_jk]

theorem four_kl (P Q : V → ℝ) :
    G.avg (leg G.k P ^ 4 * leg G.l Q ^ 2) = 3 * G.mixed P Q := by
  rw [G.swap_mixed G.hk G.hj, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne G.kl.symm G.jl.symm, G.four_jl]

theorem four_lj (P Q : V → ℝ) :
    G.avg (leg G.l P ^ 4 * leg G.j Q ^ 2) = 3 * G.mixed P Q := by
  rw [G.swap_mixed G.hl G.hj, Equiv.swap_apply_left, Equiv.swap_apply_right, G.four_jl]

theorem four_lk (P Q : V → ℝ) :
    G.avg (leg G.l P ^ 4 * leg G.k Q ^ 2) = 3 * G.mixed P Q := by
  rw [G.swap_mixed G.hl G.hj, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne G.kl G.jk.symm, G.four_jk]

theorem six (P : V → ℝ) :
    G.avg (leg G.j P ^ 6) = 15 * G.cubic (square P) := by
  have h := G.ratio G.jk G.hj G.hk (p := 1) (Derivation.map_one_eq_zero _) P 4
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, mul_one] at h
  rw [h, G.four_jk, mixed, cubic]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triple
end
