module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Separation

/-! A finite collection of inner and outer windows. Each inner density
is moved toward the origin with mass unchanged and each inner spin
receives the factor r^Δ. There is a common pair bound down to radius zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word

open Critical Critical.Interaction Collision MeasureTheory
open FirstZero (Label)
open Infrared (resize window_resize)

structure Windows (m n : ℕ) where
  inner : Fin m → Label
  outer : Fin n → Label
  small : ∀ i x, (inner i).val x ≠ 0 → ‖x‖ ≤ 1
  large : ∀ i x, (outer i).val x ≠ 0 → 1 ≤ ‖x‖

namespace Windows

variable {m n : ℕ} (W : Windows m n) {μ : FieldLaw 2} {Δ r : ℝ}

def move (r : ℝ) (i : Fin m) : Label :=
  if hr : 0 < r then ⟨resize (W.inner i).val r, window_resize (W.inner i).property hr⟩
  else W.inner i

def label (r : ℝ) : Fin m ⊕ Fin n → Label := Sum.elim (W.move r) W.outer

def unit (Δ r : ℝ) : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => r^Δ) (fun _ => 1)

theorem unit_nonneg (hr : 0 < r) (Δ : ℝ) : 0 ≤ unit (m := m) (n := n) Δ r := by
  rintro (i|j)
  · exact (Real.rpow_pos_of_pos hr Δ).le
  · exact zero_le_one

def values (μ : FieldLaw 2) (Δ r : ℝ) : Stable.Data (Fin m ⊕ Fin n) :=
  weighted μ (W.label r) (unit Δ r)

theorem pair_bound (h : Estimates μ) (hs : Scales μ Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1/2 → PairBound (W.values μ Δ r) C (r^Δ) := by
  obtain ⟨D,hd⟩ := h.separated
  obtain ⟨A,ha⟩ := (Set.finite_range fun ij : Fin m × Fin m =>
    pair μ (W.inner ij.1).val (W.inner ij.2).val).bddAbove
  obtain ⟨B,hb⟩ := (Set.finite_range fun ij : Fin n × Fin n =>
    pair μ (W.outer ij.1).val (W.outer ij.2).val).bddAbove
  obtain ⟨Z,hz⟩ := (Set.finite_range fun ij : Fin m × Fin n =>
    D * ((∫ x, (W.inner ij.1).val x) * (∫ y, (W.outer ij.2).val y))).bddAbove
  let C := max (max A B) (max Z 0)
  have ha' : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have hb' : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have hz' : Z ≤ C := (le_max_left Z 0).trans (le_max_right _ _)
  refine ⟨C,(le_max_right Z 0).trans (le_max_right _ _),?_⟩
  intro r hr hu
  have ht := (Real.rpow_pos_of_pos hr Δ).le
  have hcross (i : Fin m) (j : Fin n) :
      pair μ (W.move r i).val (W.outer j).val ≤ C := by
    refine (hd (W.move r i) (W.outer j) ?_).trans ?_
    · simpa only [move, dite_eq_left hr] using
        apart (f := W.inner i) (g := W.outer j) (W.small i) (W.large j) hr hu
    · simp only [move, dite_eq_left hr, resize_mass _ hr]
      exact (hz ⟨(i,j),rfl⟩).trans hz'
  constructor
  · intro i j
    simp only [values, weighted_pair, h.pair_real, label, unit, Sum.elim_inl,
      move, dite_eq_left hr, resize_pair hs _ _ hr]
    exact (ha ⟨(i,j),rfl⟩).trans ha'
  · intro i j
    simp only [values, weighted_pair, h.pair_real, label, unit, Sum.elim_inr, one_mul]
    exact (hb ⟨(i,j),rfl⟩).trans hb'
  · intro i j
    simp only [values, weighted_pair, h.pair_real, label, unit, Sum.elim_inl, Sum.elim_inr,
      mul_one]
    exact (mul_le_mul_of_nonneg_left (hcross i j) ht).trans_eq (mul_comm _ _)
  · intro i j
    simp only [values, weighted_pair, h.pair_real, label, unit, Sum.elim_inl, Sum.elim_inr,
      one_mul]
    rw [pair, windowPair_comm]
    exact (mul_le_mul_of_nonneg_left (hcross j i) ht).trans_eq (mul_comm _ _)

end Windows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
