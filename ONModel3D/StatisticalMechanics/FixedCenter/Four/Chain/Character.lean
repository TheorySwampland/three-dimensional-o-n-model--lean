module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Join

/-! The central and original vertices impose the coarse charge sector.
Every increment separately carries the same signed current as its endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open XY.Current (monomial direction evalHom)

def copy (n : Flow (Side E)) (a : Step E m) := Arrow.net n a.1

variable [Fintype E]

theorem charge_apply (u v : E → V) (d : E → ℤ) (x : V → Circle) :
    Merge.charge u v d x = ∏ i, (x (u i) / x (v i)) ^ d i := by
  change evalHom x (Merge.charge u v d) = _
  rw [Merge.charge, map_prod]
  simp only [map_zpow]
  rfl

theorem monomial_join (u v : E → V)
    (n : Flow (Side E)) (r : Flow (Step E m)) (x : Vertex V E m → Circle) :
    monomial (direction (χ u v)) (join E m (n,r)) x =
      Merge.charge (src u v) (dst V) (Arrow.net n) (fun j => x (.inl j)) *
        ∏ a : Step E m, x (.inr a) ^ (Arrow.net r a - copy n a) := by
  rw [net_apply, Fintype.prod_sum_type, charge_apply]
  have hp : (∏ i : Side E, (∏ j : Fin m, x (.inr (i,j))) ^ Arrow.net n i) =
      ∏ a : Step E m, x (.inr a) ^ copy n a := by
    conv_rhs => rw [Fintype.prod_prod_type]
    simp only [copy, prod_zpow]
  simp only [net_inl, net_inr, terminal_apply, step_apply, div_zpow, zpow_sub,
    prod_div_distrib]
  rw [hp, div_mul_eq_mul_div, mul_div_assoc, prod_mul_distrib, prod_inv_distrib, ← div_eq_mul_inv]

theorem prod_eq_one_iff (d : E → ℤ) :
    (∀ x : E → Circle, ∏ i, x i ^ d i = 1) ↔ d = 0 := by
  constructor
  · intro h
    funext i
    change d i = 0
    by_contra hd
    have hn := Int.cast_ne_zero (α := ℝ) |>.mpr hd
    let z := Circle.exp (Real.pi / (d i : ℝ))
    have he := h (Pi.mulSingle i z)
    rw [prod_eq_single_of_mem i (mem_univ _), Pi.mulSingle_eq_same] at he
    · unfold z at he
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hn] at he
      exact Circle.exp_pi_ne_one he
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
  · rintro rfl x
    simp

theorem monomial_join_eq (u v : E → V) (n : Flow (Side E)) (r : Flow (Step E m)) :
    monomial (direction (χ u v)) (join E m (n,r)) = 1 ↔
      Merge.charge (src u v) (dst V) (Arrow.net n) = 1 ∧ Arrow.net r = copy n := by
  constructor
  · intro h
    have hall (x : Vertex V E m → Circle) :
        monomial (direction (χ u v)) (join E m (n,r)) x = 1 := by rw [h]; rfl
    constructor
    · ext y : 1
      change Merge.charge (src u v) (dst V) (Arrow.net n) y = 1
      simpa only [monomial_join, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_zpow,
        prod_const_one, mul_one] using hall (Sum.elim y 1)
    · refine sub_eq_zero.mp ((prod_eq_one_iff (Arrow.net r - copy n)).mp fun z => ?_)
      simpa only [monomial_join, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, map_one, one_mul]
        using hall (Sum.elim 1 z)
  · rintro ⟨hn, hr⟩
    ext x : 1
    simp only [monomial_join, hr, hn, sub_self, zpow_zero, prod_const_one, mul_one]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
