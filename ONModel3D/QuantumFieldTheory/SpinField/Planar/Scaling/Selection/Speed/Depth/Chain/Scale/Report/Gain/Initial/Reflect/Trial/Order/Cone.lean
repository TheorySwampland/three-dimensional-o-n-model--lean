module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Color
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The backward dependence of the sampling order is confined to
a box around the reading. At each step the grade strictly decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {u t m n R : ℕ} {i j v : Site}

/-- The part of the order beginning at i. -/
def future (R u t : ℕ) (i : Site) : Finset Site :=
  (box R).filter fun j => rank u t i ≤ rank u t j

theorem mem_future : j ∈ future R u t i ↔ j ∈ box R ∧ rank u t i ≤ rank u t j := mem_filter

theorem self_future (u t : ℕ) (hi : i ∈ box R) : i ∈ future R u t i := mem_future.mpr ⟨hi,le_rfl⟩

theorem future_subset (R u t : ℕ) (i : Site) : future R u t i ⊆ box R := filter_subset _ _

theorem future_inside (R t : ℕ) (hi : i ∈ box u) : future R u t i ⊆ box u := by
  intro j hj
  by_contra h
  exact (rank_before t hi h).not_ge (mem_future.mp hj).2

theorem mem_future_erase : j ∈ (future R u t i).erase i ↔ j ∈ box R ∧ rank u t i < rank u t j := by
  rw [mem_erase,mem_future]
  exact ⟨fun h => ⟨h.2.1,lt_of_le_of_ne h.2.2 fun he => h.1 ((rank_injective _ _) he.symm)⟩,
    fun h => ⟨fun he => h.2.ne (congrArg _ he.symm),h.1,h.2.le⟩⟩

/-- Each possible earlier grade has an extra collar of thickness t. -/
def cone (u t m : ℕ) (v : Site) : Set Site :=
  {i | ∀ a, |i a - v a| + (grade u t i:ℤ)*t ≤ (m:ℤ)}

theorem cone_inside (hi : i ∈ cone u t m v) : i ∈ move v (box m) :=
  in_window.mpr fun a => le_trans (le_add_of_nonneg_right (by positivity)) (hi a)

theorem cone_large {b : ℕ} (h : b + (t+1)^3*t ≤ m) (hi : i ∈ move v (box b)) :
    i ∈ cone u t m v := by
  have he : (b:ℤ) + ((t+1:ℕ):ℤ)^3*t ≤ (m:ℤ) := by exact_mod_cast h
  have hg : (grade u t i:ℤ) ≤ ((t+1:ℕ):ℤ)^3 := by exact_mod_cast grade_le u t i
  exact fun a => (add_le_add (in_window.mp hi a) (mul_le_mul_of_nonneg_right hg
    (Int.natCast_nonneg t))).trans he

theorem cone_letter (hi : i ∈ box u) (hc : i ∈ cone u t m v) (hj : j ∈ move i (box t)) :
    j ∈ move v (box m) := by
  have h₁ : (1:ℤ) ≤ grade u t i := by exact_mod_cast grade_pos t hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg t)
  refine in_window.mpr fun a => ?_
  have h₃ := (abs_sub_le (j a) (i a) (v a)).trans (add_le_add (in_window.mp hj a) le_rfl)
  linarith only [hc a,h₂,h₃]

theorem cone_past (hi : i ∈ box u) (hc : i ∈ cone u t m v) (hj : j ∈ move i (box t))
    (hp : rank u t j < rank u t i) : j ∈ cone u t m v := by
  have h₁ : (grade u t j:ℤ)+1 ≤ grade u t i := by exact_mod_cast grade_before hi hj hp
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg t)
  intro a
  have h₃ := (abs_sub_le (j a) (i a) (v a)).trans (add_le_add (in_window.mp hj a) le_rfl)
  linarith only [hc a,h₂,h₃]

theorem cone_size {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ht : t ≤ ℓ) (hm : 64*ℓ^4 ≤ m) :
    3*ℓ+(t+1)^3*t ≤ m := by
  have he : (t+1)^3*t ≤ (2*ℓ)^3*ℓ :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) ht
  have h : ℓ ≤ ℓ^4 := le_self_pow₀ hℓ (by norm_num)
  nlinarith only [he,h,hm]

/-- A box of local observations that reaches the outside of U misses
the entire region where the two words may differ. -/
theorem misses_inner {r : ℕ} (h : r + 2*m ≤ u) (hv : ¬move v (box m) ⊆ box u) :
    Disjoint (move v (box m)) (box r) := by
  refine disjoint_left.mpr fun i hi hr => hv (fun j hj => ?_)
  refine (box_mem_iff _ _).mpr fun a => ?_
  have h₁ := abs_le.mp (in_window.mp hi a)
  have h₂ := abs_le.mp (in_window.mp hj a)
  have h₃ := (box_mem_iff _ _).mp hr a
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
