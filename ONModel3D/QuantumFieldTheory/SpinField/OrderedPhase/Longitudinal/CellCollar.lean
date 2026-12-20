module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The boundary layer for indicator approximation in longitudinal-zero/proof.md,
line 33. Removing the first and last coarse layers on each axis gives an
exact count at every finer dyadic scale. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter
open scoped Topology

def interiorCell (m : ℕ) : Finset (Cell m) :=
  Fintype.piFinset fun _ : Fin 3 =>
    Finset.Ioo 0 (⟨2^m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ : Fin (2^m))

theorem mem_interiorCell {m : ℕ} {i : Cell m} :
    i ∈ interiorCell m ↔ ∀ d, 1 ≤ (i d).val ∧ (i d).val < 2^m - 1 := by
  simp only [interiorCell, Fintype.mem_piFinset, Finset.mem_Ioo]
  rfl

theorem card_interiorCell (m : ℕ) : (interiorCell m).card = (2^m - 2)^3 := by
  simp [interiorCell, Nat.sub_sub]

def cellCollar (n l : ℕ) : Finset (Cell n) :=
  Finset.univ.filter fun i => bucket n l i ∉ interiorCell l

variable {n l : ℕ}

theorem mem_cellCollar {i : Cell n} :
    i ∈ cellCollar n l ↔ bucket n l i ∉ interiorCell l := by
  simp [cellCollar]

theorem card_cellCollar_compl (h : l ≤ n) :
    (cellCollar n l)ᶜ.card = (2^l - 2)^3 * (2^(n-l))^3 := by
  have he : (cellCollar n l)ᶜ.card =
      ((interiorCell l) ×ˢ (Finset.univ : Finset (Cell (n-l)))).card := by
    apply Finset.card_equiv (cellEquiv h)
    intro i
    simp [mem_cellCollar, cellEquiv_fst]
  rw [he, Finset.card_product, card_interiorCell, Finset.card_univ, card_cell]

theorem cellCollar_ratio (h : l ≤ n) :
    ((cellCollar n l).card : ℝ) / ((2 : ℝ)^n)^3 =
      1 - (((2^l - 2 : ℕ) : ℝ) / (2 : ℝ)^l)^3 := by
  have hc := Finset.card_add_card_compl (cellCollar n l)
  rw [card_cellCollar_compl h, card_cell] at hc
  have he := congrArg (Nat.cast : ℕ → ℝ) hc
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [eq_sub_of_add_eq he, sub_div, div_self (by positivity), ← mul_pow, ← div_pow]
  congr 2
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.sub_add_cancel h]

theorem tendsto_cellCollar_ratio :
    Tendsto (fun l : ℕ => 1 - (((2^l - 2 : ℕ) : ℝ) / (2 : ℝ)^l)^3)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℕ => (2 : ℝ) / 2^l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hi : Tendsto (fun l : ℕ => ((2^l - 2 : ℕ) : ℝ) / (2 : ℝ)^l) atTop (𝓝 1) := by
    rw [← sub_zero (1 : ℝ)]
    refine (tendsto_const_nhds.sub ht).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have h2 : 2 ≤ (2 : ℕ)^l := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hl
    simp only [Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      div_self (by positivity : (2 : ℝ)^l ≠ 0)]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.pow 3)

theorem cell_interior_bounds (h : l ≤ n) {i : Cell n} (hi : i ∉ cellCollar n l)
    (d : Fin 3) :
    1 / (2 : ℝ)^l ≤ ((i d).val : ℝ) / (2 : ℝ)^n ∧
    ((i d).val : ℝ) / (2 : ℝ)^n ≤ 1 - 1 / (2 : ℝ)^l := by
  have hb : bucket n l i ∈ interiorCell l := by
    by_contra hn
    exact hi (mem_cellCollar.mpr hn)
  obtain ⟨hl, hu⟩ := mem_interiorCell.mp hb d
  rw [bucket_val] at hl hu
  have hp : 0 < (2 : ℕ)^(n-l) := by positivity
  have hlo : 2^(n-l) ≤ (i d).val := by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hp).mp hl
  have hup : (i d).val + 2^(n-l) ≤ 2^n := by
    have hu' := (Nat.div_lt_iff_lt_mul hp).mp hu
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_sub_of_le h] at hu'
    omega
  have hf : 1 / (2 : ℝ)^l = (2 : ℝ)^(n-l) / (2 : ℝ)^n := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel h]
  rw [hf, le_sub_iff_add_le, ← add_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast And.intro hlo hup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
