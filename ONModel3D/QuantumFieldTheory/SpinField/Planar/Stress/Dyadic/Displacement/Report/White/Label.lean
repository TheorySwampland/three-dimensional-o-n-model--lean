module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition

/-!
# A scale-independent finite labelling of the annular lattice sites
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

abbrev Label (n : ℕ) := Fin 2 × (Fin 3 → Fin (6*n+1))

abbrev rows (n : ℕ) := Fintype.card (Label n)

def offset (i : Index r) (j : Fin 3) :=
  (i.1.val j + 3*(r:ℤ)).toNat

theorem index_bounds (i : Index r) (j : Fin 3) :
    -(3*(r:ℤ)) ≤ i.1.val j ∧ i.1.val j ≤ 3*(r:ℤ) := by
  have h := coord_le (Finset.mem_sdiff.mp i.1.property).1 j
  omega

theorem offset_le (i : Index r) (j : Fin 3) : offset i j ≤ 6*r := by
  have hi := index_bounds i j
  unfold offset
  omega

theorem bin_le (i : Index r) (j : Fin 3) (n : ℕ) :
    offset i j * n / r ≤ 6*n := by
  refine Nat.div_le_of_le_mul ?_
  exact (Nat.mul_le_mul_right n (offset_le i j)).trans_eq (by ring)

def label (n : ℕ) (i : Index r) : Label n :=
  (i.2, fun j => ⟨offset i j * n / r, Nat.lt_succ_of_le (bin_le _ _ _)⟩)

def tag (n : ℕ) (i : Index r) : Fin (rows n) :=
  Fintype.equivFin (Label n) (label n i)

def color (n : ℕ) (j : Fin (rows n)) :=
  ((Fintype.equivFin (Label n)).symm j).1

theorem colored (n : ℕ) (i : Index r) : color n (tag n i) = i.2 := by
  simp [color,tag,label]

variable {n : ℕ}

theorem bin_gap {x y : ℕ} (hn : 0 < n) (hr : 0 < r) (h : x*n/r = y*n/r) :
    x ≤ y + r/n := by
  have ht := (Nat.div_lt_iff_lt_mul hr).mp
    (show x*n/r < y*n/r + 1 by omega)
  rw [add_mul,one_mul] at ht
  have hm := Nat.div_mul_le_self (y*n) r
  have hd : x-y ≤ r/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.sub_mul];omega)
  omega

theorem near (hn : 0 < n) (hr : 0 < r) {i k : Index r}
    (h : tag n i = tag n k) : i.1.val-k.1.val ∈ box (r/n) := by
  have hl : label n i = label n k := (Fintype.equivFin (Label n)).injective h
  rw [box_mem_iff]
  intro j
  have he : offset i j * n / r = offset k j * n / r :=
    congrArg (fun x : Label n => (x.2 j).val) hl
  have h₁ := bin_gap hn hr he
  have h₂ := bin_gap hn hr he.symm
  have hi := index_bounds i j
  have hk := index_bounds k j
  rw [Pi.sub_apply]
  unfold offset at h₁ h₂
  omega

theorem index_card (hr : 1 ≤ r) : Fintype.card (Index r) ≤ 686 * r^3 := by
  change Fintype.card (↥(band r) × Fin 2) ≤ 686*r^3
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  have h : (band r).card ≤ (box (3*r)).card := Finset.card_le_card Finset.sdiff_subset
  rw [box_card] at h
  have hs := h.trans (Nat.pow_le_pow_left (show 2*(3*r)+1 ≤ 7*r by omega) 3)
  exact (Nat.mul_le_mul_right 2 hs).trans_eq (by ring)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
