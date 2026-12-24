module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Crest
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Telescope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The set above the random surface. It increases with the parameters, and
raising all parameters of one scale is lowering the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset

variable {J M n : ℕ} {j : Fin (J + 1)} {x : Site} {ξ ζ : Label J M → ℝ} {z z' t : ℝ}

open scoped Classical in
/-- The sites of the box above the threshold. Sites deeper than `n` are always kept. -/
def carve (n : ℕ) (z : ℝ) (ξ : Label J M → ℝ) : Finset Site :=
  {x ∈ box M | 0 ≤ rim M x ∧ ((n:ℤ) ≤ rim M x ∨ z ≤ crest ξ x)}

theorem mem_carve : x ∈ carve n z ξ ↔ 0 ≤ rim M x ∧ ((n:ℤ) ≤ rim M x ∨ z ≤ crest ξ x) := by
  rw [carve, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_rim h.1, h⟩⟩

theorem inner_subset_carve : inner M n ⊆ carve n z ξ := fun _ h =>
  mem_carve.mpr ⟨(Int.natCast_nonneg n).trans (mem_inner.mp h), .inl (mem_inner.mp h)⟩

theorem carve_subset_outer : carve n z ξ ⊆ outer M := fun _ h => mem_outer.mpr (mem_carve.mp h).1

theorem carve_subset_box : carve n z ξ ⊆ box M := fun _ h => mem_box_of_rim (mem_carve.mp h).1

theorem carve_subset (h : ∀ x, z' ≤ crest ξ x → z ≤ crest ζ x) : carve n z' ξ ⊆ carve n z ζ :=
  fun x hx => mem_carve.mpr ⟨(mem_carve.mp hx).1, (mem_carve.mp hx).2.imp_right (h x)⟩

theorem crest_mono (h : ξ ≤ ζ) (x : Site) : crest ξ x ≤ crest ζ x :=
  add_le_add_right (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (cap_nonneg _ _ _)) _

theorem carve_mono (h : ξ ≤ ζ) : carve n z ξ ⊆ carve n z ζ :=
  carve_subset fun x hx => hx.trans (crest_mono h x)

/-- The parameters of one scale. -/
def tier (j : Fin (J + 1)) : Finset (Label J M) := univ.filter fun a => a.1 = j

theorem mem_tier {a : Label J M} : a ∈ tier j ↔ a.1 = j := by
  rw [tier, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]

theorem crest_raise_le (ht : 0 ≤ t) (x : Site) :
    crest (ξ + raise (tier j) t) x ≤ crest ξ x + t := by
  have h : relief (ξ + raise (tier j) t) x =
      relief ξ x + ∑ u : ↥(box (2 * M)), cap j u x * t := by
    simp only [relief, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [sum_label (fun i u => cap i u x), Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun u _ => by
        rw [raise_apply, ite_eq_left (mem_tier (a := (j, u)).mpr rfl)]
    · refine fun i _ hi => Finset.sum_eq_zero fun u _ => ?_
      rw [raise_apply, ite_eq_right fun h => hi (mem_tier (a := (i, u)).mp h), mul_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim
  rw [crest, h, crest, ← add_assoc, ← Finset.sum_mul]
  exact add_le_add_right (mul_le_of_le_one_left ht (sum_cap_le Subtype.val_injective j x)) _

/-- Raising all parameters of one scale is lowering the threshold. -/
theorem carve_raise (ht : 0 ≤ t) : carve n z (ξ + raise (tier j) t) ⊆ carve n (z - t) ξ :=
  carve_subset fun x hx => by
    have := crest_raise_le (ξ := ξ) (j := j) ht x
    linarith only [hx, this]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
