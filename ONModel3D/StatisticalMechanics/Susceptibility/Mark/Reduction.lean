module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Signal

/-! An order-six reading on the cone is fifteen times the product of its
quadratic contraction on three distinct axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open MvPolynomial
open FixedCenter.Large.Projection

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

/-- The quadratic contraction on one axis. -/
def contraction (P Q R : V → ℝ) : Reading V N := square P - square Q - square R

namespace Triple

variable (G : Triple N V E)

theorem avg_C (r : ℝ) (p : Poly V N) : G.avg (C r * p) = r * G.avg p :=
  expect_C_mul _ _

theorem contraction_two (P Q R : V → ℝ) :
    G.moment P Q R 2 = G.avg (contraction P Q R G.j) := by
  rw [moment_two, map_sub, map_sub, G.swap_power G.hk G.hj, G.swap_power G.hl G.hj,
    contraction, Pi.sub_apply, Pi.sub_apply, map_sub, map_sub]
  rfl

theorem contraction_six (P Q R : V → ℝ) :
    G.moment P Q R 6 = 15 * G.cubic (contraction P Q R) := by
  have h1 := G.cubic_three (square_equivariant P) (square_equivariant Q).neg
    (square_equivariant R).neg
  have hn (A : Reading V N) : G.cubic (-A) = -G.cubic A := by
    simp only [cubic, form_neg_left, form_neg_middle, form_neg_right, neg_neg]
  simp only [form_neg_left, form_neg_middle, form_neg_right, hn, neg_neg] at h1
  have h2 (Q : V → ℝ) : G.avg (leg G.k Q ^ 6) = 15 * G.cubic (square Q) :=
    (G.swap_power G.hk G.hj Q 6).trans (G.six Q)
  have h3 (R : V → ℝ) : G.avg (leg G.l R ^ 6) = 15 * G.cubic (square R) :=
    (G.swap_power G.hl G.hj R 6).trans (G.six R)
  have h4 : G.avg (leg G.j P ^ 2 * leg G.k Q ^ 2 * leg G.l R ^ 2) =
      G.form (square P) (square Q) (square R) := rfl
  rw [moment_six, contraction, sub_eq_add_neg, sub_eq_add_neg, h1]
  simp only [evenSix, map_add, map_sub, avg_C, six, h2, h3, four_jk, four_jl, four_kj,
    four_kl, four_lj, four_lk, h4, mixed]
  ring

/-- The trilinear contraction obeys the Gaussian bound for a causal table. -/
theorem contraction_le {P Q R : V → ℝ}
    (hc : direction G.j G.k G.l P Q R ∈ LeeYang.causal V G.j) :
    G.cubic (contraction P Q R) ≤ (G.avg (contraction P Q R G.j)) ^ 3 := by
  have h : G.moment P Q R 6 ≤ 15 * G.moment P Q R 2 ^ 3 :=
    signal_sixth G.jk G.jl G.kl G.hj G.hk G.hl G.ferro hc
  rw [G.contraction_six, G.contraction_two] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end Triple

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
