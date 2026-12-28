module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import Mathlib.Tactic.Linarith

/-! A unit cost on every sufficiently long dense interval forces
linear growth on dense intervals. The rightmost marked point retains
all but one unit in the count, even when it is isolated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open IntegerCharge.Growth.History (count sum_count Pays prefix_bound)
open scoped Classical

variable {V : ℕ → ℝ} {E : Set ℕ} {i j : ℕ}

private theorem translated (E : Set ℕ) (i p q : ℕ) :
    count {v | i+v ∈ E} p q = count E (i+p) (i+q) := by
  unfold count
  refine Finset.card_bij (fun v _ => i+v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hv
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, he⟩
  · exact fun _ _ _ _ h => Nat.add_left_cancel h
  intro v hv
  obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hv
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hmem
  have h : i+(v-i) = v := Nat.add_sub_of_le (by omega)
  refine ⟨v-i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, h⟩
  exact show i+(v-i) ∈ E by rwa [h]

theorem count_bound (hm : Monotone V) (hp : Pays E V) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ L > (0:ℝ), ∀ i j : ℕ, i ≤ j → (count E i j : ℝ) ≤
      ζ * ((j:ℝ)-i) + L * (V j - V i) + L := by
  obtain ⟨L,hL,h⟩ := hp ζ hζ
  refine ⟨L, Nat.cast_pos.mpr hL, fun i j hij => ?_⟩
  have hs : ∀ p q : ℕ, p+L ≤ q →
      ζ * ((q:ℝ)-p) ≤ (count {v | i+v ∈ E} p q : ℝ) →
      V (i+p) + 1 ≤ V (i+q) := by
    intro p q hpq ht
    rw [translated] at ht
    apply h (i+p) (i+q) (by omega)
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub]
    exact ht
  have hv : Monotone (fun p => V (i+p)) := fun _ _ hpq => hm (Nat.add_le_add_left hpq _)
  have hu := prefix_bound hv hζ.le hL hs (j-i)
  rwa [translated, Nat.add_zero, Nat.add_sub_of_le hij, Nat.cast_sub hij] at hu

theorem last (h : 0 < count E i j) :
    ∃ k, i ≤ k ∧ k < j ∧ k ∈ E ∧ count E k j = 1 := by
  let S := (Finset.Ico i j).filter (· ∈ E)
  have hS : S.Nonempty := Finset.card_pos.mp h
  let k := S.max' hS
  obtain ⟨hk, he⟩ := Finset.mem_filter.mp (show k ∈ S from S.max'_mem hS)
  obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
  refine ⟨k, hik, hkj, he, Finset.card_eq_one.mpr ⟨k, ?_⟩⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hkv,hvj⟩,hv⟩
    exact le_antisymm (Finset.le_max' S v (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hik.trans hkv,hvj⟩,hv⟩)) hkv
  rintro rfl
  exact ⟨⟨le_rfl,hkj⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
