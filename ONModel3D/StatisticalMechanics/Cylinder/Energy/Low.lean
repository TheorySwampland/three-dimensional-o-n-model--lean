module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Pair
import Mathlib.Tactic.Linarith

/-! At or below 4π there are at most two slots. Two slots force
the common minimum frequency 2π for each individual oscillator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

def doubles : Finset Occupation := ordered.image pair

def stationary : Finset Occupation := opposite.image pair

theorem doubles_card : doubles.card = 10 :=
  (card_image_iff.mpr pair_inj).trans ordered_card

theorem stationary_card : stationary.card = 2 := by
  refine (card_image_iff.mpr ?_).trans opposite_card
  exact pair_inj.mono (show (↑opposite : Set (Fin 4 × Fin 4)) ⊆ ↑ordered from
    fun _ hp => (mem_filter.mp hp).1)

variable {a : Occupation}

theorem charge_low (hf : frequency a ≤ 4 * π) : charge a ≤ 2 := by
  have h : (charge a : ℝ) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
    linarith only [charge_le a, hf]
  exact_mod_cast h

theorem unit_pair (hf : frequency a ≤ 4 * π) (hc : charge a = 2) :
    ∃ p ∈ ordered, pair p = a := by
  obtain ⟨k,l,rfl⟩ := (charge_two _).mp hc
  rw [frequency_add, frequency_single, frequency_single, Nat.cast_one, mul_one, mul_one] at hf
  have hsum : length k + length l ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
    linarith only [hf]
  obtain ⟨i,rfl⟩ := length_eq_one.mp
    (le_antisymm (by linarith only [hsum,length_ge l] : length k ≤ 1) (length_ge _))
  obtain ⟨j,rfl⟩ := length_eq_one.mp
    (le_antisymm (by linarith only [hsum,length_ge (unitMode i)] : length l ≤ 1) (length_ge _))
  rcases le_total i j with h | h
  · exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩
  exact ⟨(j,i), mem_filter.mpr ⟨mem_univ _,h⟩, add_comm _ _⟩

theorem mem_doubles : a ∈ doubles ↔ charge a = 2 ∧ frequency a = 4 * π := by
  constructor
  · rintro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨pair_charge p, pair_frequency p⟩
  rintro ⟨hc,hf⟩
  exact mem_image.mpr (unit_pair hf.le hc)

theorem mem_stationary : a ∈ stationary ↔ a ∈ doubles ∧ totalMomentum a = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ho,hz⟩ := mem_filter.mp hp
    exact ⟨mem_image.mpr ⟨p,ho,rfl⟩,(pair_momentum p).trans hz⟩
  rintro ⟨h,hz⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(pair_momentum p).symm.trans hz⟩,rfl⟩

theorem charge_below (hf : frequency a < 4 * π) : charge a ≤ 1 := by
  have h := charge_low hf.le
  by_contra! he
  have hm : a ∈ doubles := mem_image.mpr (unit_pair hf.le (by omega))
  exact hf.ne (mem_doubles.mp hm).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
