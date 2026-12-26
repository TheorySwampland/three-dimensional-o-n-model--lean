module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-slot part of the first cluster is indexed by unordered
pairs of unit modes, including the four repeated pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

def ordered : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 ≤ p.2

def opposite : Finset (Fin 4 × Fin 4) :=
  ordered.filter fun p => (unitMode p.1).val + (unitMode p.2).val = 0

def pair (p : Fin 4 × Fin 4) : Occupation :=
  Finsupp.single (unitMode p.1) 1 + Finsupp.single (unitMode p.2) 1

theorem ordered_card : ordered.card = 10 := by decide

theorem opposite_card : opposite.card = 2 := by decide

theorem pair_charge (p : Fin 4 × Fin 4) : charge (pair p) = 2 := by
  rw [pair, charge_add, charge_single, charge_single]

theorem pair_frequency (p : Fin 4 × Fin 4) : frequency (pair p) = 4*π := by
  rw [pair, frequency_add, frequency_single, frequency_single, unit_length, unit_length]
  push_cast
  ring

theorem pair_momentum (p : Fin 4 × Fin 4) :
    totalMomentum (pair p) = (unitMode p.1).val + (unitMode p.2).val := by
  rw [pair, momentum_add, momentum_single, momentum_single, one_smul, one_smul]

private theorem first_le_first {p q : Fin 4 × Fin 4} (hp : p ∈ ordered)
    (h : pair p = pair q) : p.1 ≤ q.1 := by
  by_contra! he
  have h₁ := unit_injective.ne he.ne
  have h₂ := unit_injective.ne (he.trans_le (mem_filter.mp hp).2).ne
  have hc := DFunLike.congr_fun h (unitMode q.1)
  rw [pair, pair, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h₁,
    Finsupp.single_eq_of_ne h₂, Finsupp.single_eq_same] at hc
  omega

theorem pair_inj : Set.InjOn pair ↑ordered := by
  intro p hp q hq h
  have hf := le_antisymm (first_le_first hp h) (first_le_first hq h.symm)
  apply Prod.ext hf
  rw [pair, pair, hf] at h
  exact unit_injective (Finsupp.single_left_injective one_ne_zero (add_left_cancel h))

theorem charge_one (a : Occupation) : charge a = 1 ↔ ∃ k, a = Finsupp.single k 1 := by
  rw [charge_eq, Finsupp.sum_eq_one_iff]

theorem charge_two (a : Occupation) :
    charge a = 2 ↔ ∃ k l, a = Finsupp.single k 1 + Finsupp.single l 1 := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finsupp.exists_le_degree_eq a 1 (by rw [← charge_degree,h]; decide)
    obtain ⟨c,rfl⟩ := le_iff_exists_add.mp hb
    rw [← charge_degree] at he
    rw [charge_add, he] at h
    obtain ⟨k,rfl⟩ := (charge_one b).mp he
    obtain ⟨l,rfl⟩ := (charge_one c).mp (by omega)
    exact ⟨k,l,rfl⟩
  rintro ⟨k,l,rfl⟩
  rw [charge_add, charge_single, charge_single]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
