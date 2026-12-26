module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Chart
public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Product
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Chart

/-! Replacing the bonds crossing the sides of each block by periodic bonds
inside the block changes its potential by at most `4 * β * M`. This uses
only the two boundary rows of outgoing bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open Stiffness.Slab (Plate fieldPotential)
open FixedCenter.Large.Charge (sectionPotential sectionTarget bondPotential_apply)
open FixedCenter.Large.Response (abs_inner_spin_le)
open scoped InnerProductSpace

variable {N : ℕ+} {r M : ℕ} {β : ℝ}

def lateral (σ : Plate M → Spin N) (x : Plate M) : ℝ :=
  ⟪(σ x).val, (σ (x.1+1,x.2)).val⟫_ℝ + ⟪(σ x).val, (σ (x.1,x.2+1)).val⟫_ℝ

def seam (x : Plate M) : ℝ :=
  (if x.1 = -1 then 2 else 0) + (if x.2 = -1 then 2 else 0)

theorem abs_bond_sub (s t u : Spin N) :
    |⟪s.val, t.val⟫_ℝ - ⟪s.val, u.val⟫_ℝ| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_inner_spin_le s t) (abs_inner_spin_le s u)).trans_eq
    one_add_one_eq_two)

variable [NeZero r] [NeZero M]

theorem fieldPotential_eq (β : ℝ) (i : Fin N) (h : ℝ) (σ : Plate M → Spin N) :
    fieldPotential β i h M σ = ∑ x, (β * lateral σ x + h * (σ x).val i) := by
  change sectionPotential N β M σ + h * ∑ x, (σ x).val i = _
  rw [sectionPotential, bondPotential_apply, Fintype.sum_prod_type,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Fin.sum_univ_two, sectionTarget, ite_true, one_ne_zero, ite_false, lateral]

theorem sum_seam (M : ℕ) [NeZero M] : ∑ x : Plate M, seam x = 4 * (M : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [seam, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp
  ring

theorem lateral_sub_le (σ : Plate (r*M) → Spin N) (p : Block r) (x : Plate M) :
    |lateral σ (chart r M (p,x)) - lateral (fun u => σ (chart r M (p,u))) x| ≤ seam x := by
  rw [lateral, lateral, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hx : x.1 = -1
    · rw [ite_eq_left hx]
      exact abs_bond_sub _ _ _
    rw [ite_eq_right hx, chart_first p x hx, sub_self, abs_zero]
  · by_cases hx : x.2 = -1
    · rw [ite_eq_left hx]
      exact abs_bond_sub _ _ _
    rw [ite_eq_right hx, chart_second p x hx, sub_self, abs_zero]

theorem fieldPotential_sub_le (hβ : 0 ≤ β) (i : Fin N) (h : ℝ) (σ : Plate (r*M) → Spin N) :
    |fieldPotential β i h (r*M) σ - copies (chart r M) (fieldPotential β i h M) σ| ≤
      4 * β * M * (r : ℝ) ^ 2 := by
  rw [fieldPotential_eq, ← (chart r M).sum_comp, Fintype.sum_prod_type, copies_apply]
  simp only [fieldPotential_eq, ← Finset.sum_sub_distrib, add_sub_add_right_eq_sub, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p : Block r, ∑ x : Plate M, β * seam x := by
      refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left (lateral_sub_le σ p x) hβ
    _ = _ := by
      simp only [← Finset.mul_sum, sum_seam, Finset.sum_const, Finset.card_univ, Block,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section
end
