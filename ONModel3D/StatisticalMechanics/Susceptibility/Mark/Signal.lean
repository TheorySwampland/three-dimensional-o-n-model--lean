module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Cone
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Axis

/-! A reflection removes every odd occurrence of either imaginary transverse
coordinate in the real part of the second and sixth powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open ExternalField.Decay (graphAction continuous_graphAction)
open LayerBridge.Capacity (mean_add mean_neg mean_const_mul)

variable {N : ℕ+} {V E : Type}

theorem complex_two (a b c : ℝ) :
    -((-Complex.I * a + b + c) ^ 2).re - ((-Complex.I * a + (-b : ℝ) + c) ^ 2).re =
      2 * (a ^ 2 - b ^ 2 - c ^ 2) := by
  simp [sq]
  ring

theorem complex_six (a b c : ℝ) :
    -((-Complex.I * a + b + c) ^ 6).re - ((-Complex.I * a + (-b : ℝ) + c) ^ 6).re =
      2 * (a ^ 6 - b ^ 6 - c ^ 6 +
        15 * (b ^ 4 * a ^ 2 + c ^ 4 * a ^ 2 - a ^ 4 * b ^ 2 - a ^ 4 * c ^ 2 -
          b ^ 4 * c ^ 2 - c ^ 4 * b ^ 2) + 90 * (a ^ 2 * b ^ 2 * c ^ 2)) := by
  have hp (z : ℂ) : (z ^ 6).re =
      z.re ^ 6 - 15 * z.re ^ 4 * z.im ^ 2 + 15 * z.re ^ 2 * z.im ^ 4 - z.im ^ 6 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [hp, hp]
  simp
  ring

/-- The surviving polynomial of degree six, before the three rotations. -/
def evenSix (a b c : Poly V N) : Poly V N :=
  a ^ 6 - b ^ 6 - c ^ 6 +
    C 15 * (b ^ 4 * a ^ 2 + c ^ 4 * a ^ 2 - a ^ 4 * b ^ 2 - a ^ 4 * c ^ 2 -
      b ^ 4 * c ^ 2 - c ^ 4 * b ^ 2) + C 90 * (a ^ 2 * b ^ 2 * c ^ 2)

namespace Triple

variable [Fintype V] [Fintype E] (G : Triple N V E)

def moment (P Q R : V → ℝ) (n : ℕ) : ℝ :=
  -mean (graphAction G.u G.v G.J G.w 0)
    (fun σ => (signal G.j (direction G.j G.k G.l P Q R) σ ^ n).re)

theorem even_part (P Q R : V → ℝ) (n : ℕ) (p : Poly V N)
    (h : ∀ σ, let a := projection P G.j σ
              let b := projection Q G.k σ
              let c := projection R G.l σ
              (-((-Complex.I * a + b + c) ^ n).re - ((-Complex.I * a + (-b : ℝ) + c) ^ n).re) =
                2 * ev p σ) : G.moment P Q R n = G.avg p := by
  let H := graphAction G.u G.v G.J G.w 0
  let X := signal G.j (direction G.j G.k G.l P Q R)
  let F := fun σ => (X σ ^ n).re
  have hc : Continuous F := Complex.continuous_re.comp ((continuous_signal _ _).pow n)
  have hr : Continuous (reflect (V := V) G.k) := FixedCenter.Large.Sign.continuous_flip _
  have he (σ : V → Spin N) : -F σ - F (reflect G.k σ) = 2 * ev p σ := by
    simp only [F, X, signal_direction G.jk G.jl, projection_reflect, projection_reflect_ne G.jk,
      projection_reflect_ne G.kl.symm]
    exact h σ
  have hm : mean H (fun σ => -F σ - F (reflect G.k σ)) = 2 * mean H (ev p) := by
    rw [funext he, mean_const_mul]
  rw [LayerBridge.Capacity.mean_sub (F := fun σ => -F σ) (G := fun σ => F (reflect G.k σ))
    H hc.neg (hc.comp hr) (continuous_graphAction ..),
    mean_neg, mean_reflect G.hk F] at hm
  change -mean H F = mean H (ev p)
  linarith only [hm]

theorem moment_two (P Q R : V → ℝ) :
    G.moment P Q R 2 = G.avg (leg G.j P ^ 2 - leg G.k Q ^ 2 - leg G.l R ^ 2) := by
  refine G.even_part P Q R 2 _ fun σ => ?_
  simp only [ev_sub, ev_pow, ev_leg]
  exact complex_two _ _ _

theorem moment_six (P Q R : V → ℝ) :
    G.moment P Q R 6 = G.avg (evenSix (leg G.j P) (leg G.k Q) (leg G.l R)) := by
  refine G.even_part P Q R 6 _ fun σ => ?_
  simp only [evenSix, ev_add, ev_sub, ev_mul, ev_pow, ev_C, ev_leg]
  exact complex_six _ _ _

end Triple

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
