module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The four unit momenta on the square are distinct. The order gives
one adjacent pair of opposite momenta on each coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

def unitMode : Fin 4 → Mode :=
  ![⟨![1,0], by decide⟩, ⟨![-1,0], by decide⟩, ⟨![0,1], by decide⟩, ⟨![0,-1], by decide⟩]

theorem unit_injective : Function.Injective unitMode := by
  intro i j h
  exact (by decide : ∀ a b : Fin 4, unitMode a = unitMode b → a = b) i j h

theorem unit_length (i : Fin 4) : length (unitMode i) = 1 := by
  rw [← sq_eq_sq₀ (length_nonneg _) zero_le_one, length_sq, Fin.sum_univ_two]
  fin_cases i <;> norm_num [unitMode]

private theorem unit_cases {x y : ℤ} (h : x^2 + y^2 = 1) :
    x = 1 ∧ y = 0 ∨ x = -1 ∧ y = 0 ∨ x = 0 ∧ y = 1 ∨ x = 0 ∧ y = -1 := by
  by_cases hx : x = 0
  · rw [hx, zero_pow (by decide : 2 ≠ 0), zero_add, sq_eq_one_iff] at h
    exact Or.inr (Or.inr (h.imp (And.intro hx) (And.intro hx)))
  have hy : y = 0 := by
    by_contra h'
    have hx' := sq_pos_of_ne_zero hx
    have hy' := sq_pos_of_ne_zero h'
    omega
  rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_one_iff] at h
  exact h.elim (fun he => .inl ⟨he,hy⟩) (fun he => .inr (.inl ⟨he,hy⟩))

theorem length_eq_one {k : Mode} : length k = 1 ↔ ∃ i : Fin 4, k = unitMode i := by
  constructor
  · intro h
    have he := length_sq k
    rw [h, one_pow, Fin.sum_univ_two] at he
    have hi : k.val 0 ^ 2 + k.val 1 ^ 2 = 1 := by exact_mod_cast he.symm
    rcases unit_cases hi with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨0,Subtype.ext (by funext i; fin_cases i; exact hx; exact hy)⟩
    · exact ⟨1,Subtype.ext (by funext i; fin_cases i; exact hx; exact hy)⟩
    · exact ⟨2,Subtype.ext (by funext i; fin_cases i; exact hx; exact hy)⟩
    · exact ⟨3,Subtype.ext (by funext i; fin_cases i; exact hx; exact hy)⟩
  rintro ⟨i,rfl⟩
  exact unit_length i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
