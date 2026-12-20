module

public import ONModel3D.StatisticalMechanics.Lateral.Action
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Position

/-! A single skew insertion, supported on a subwindow of a transfer
section, as in ising-ii/lateral.md, lines 7–22. Its cost is independent
of the size of the section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum

structure Block (N : ℕ+) (B : Finset Site) where
  S : Finset Site
  sub : S ⊆ B
  a : C(Pattern N S,ℝ)
  d : C(Pattern N S,ℝ)
  t : ℝ

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

def penalty (β : ℝ) (a d : C(Pattern N S,ℝ)) : ℝ := 4 * form β a a * form β d d

theorem penalty_nonneg (hβ : 0 ≤ β) (a d : C(Pattern N S,ℝ)) : 0 ≤ penalty β a d :=
  mul_nonneg (mul_nonneg (by norm_num) (form_nonneg hβ a)) (form_nonneg hβ d)

namespace Block

variable (u : Block N B)

def weight (β : ℝ) : C(Pattern N B × Pattern N B,ℝ) :=
  1 + u.t • liftTest u.sub (anti β u.a u.d)

def cost (β : ℝ) : ℝ := penalty β u.a u.d * u.t^2

def apply (β : ℝ) (G : C(Pattern N B,ℝ)) : C(Pattern N B,ℝ) :=
  G + u.t • skew u.sub β u.a u.d G

theorem weight_apply (β : ℝ) (x y : Pattern N B) :
    u.weight β (x,y) = 1 + u.t * anti β u.a u.d (cut u.sub x,cut u.sub y) := rfl

theorem cost_nonneg (hβ : 0 ≤ β) : 0 ≤ u.cost β :=
  mul_nonneg (penalty_nonneg hβ _ _) (sq_nonneg _)

theorem form_apply_le (hβ : 0 ≤ β) (G : C(Pattern N B,ℝ)) :
    form β (u.apply β G) (u.apply β G) ≤ Real.exp (u.cost β) * form β G G := by
  refine (form_skew_le u.sub hβ u.a u.d u.t G).trans (mul_le_mul_of_nonneg_right ?_
    (form_nonneg hβ G))
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem integral_weight (β : ℝ) (G : C(Pattern N B,ℝ)) (x : Pattern N B)
    (w : C(Pattern N (B \ u.S),ℝ)) :
    (∫ y, kernel N B β x y * (w (cut Finset.sdiff_subset y) * u.weight β (x,y) * G y)
      ∂reference N B) =
      ∫ y, kernel N B β x y * (w (cut Finset.sdiff_subset y) * u.apply β G y) ∂reference N B :=
  integral_skew u.sub β u.a u.d u.t G x w

end Block

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
