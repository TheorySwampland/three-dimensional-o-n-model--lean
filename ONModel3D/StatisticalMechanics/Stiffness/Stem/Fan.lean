module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Route
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The average over the spreading paths from a site. The weights are at most one
on a line of length 2 n and of order 1 / n elsewhere, their sum is 4 n, and the
ends are uniform in a cube of n ^ 3 sites, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram
open Directional (adjacent)
open scoped Classical

variable {z : Site} {k : Fin 3} {s : ℤ} {n : ℕ} {f w : Site → ℝ} {B : ℝ}

/-- The common first part of the paths. -/
def fanLine (z : Site) (k : Fin 3) (s : ℤ) (n : ℕ) : Finset Site :=
  (Finset.range (2 * n)).image fun j : ℕ => spot z k s j 0 0

/-- The first transverse legs. -/
def fanPlate (z : Site) (k : Fin 3) (s : ℤ) (n : ℕ) : Finset Site :=
  (Finset.range n ×ˢ Finset.range n).image fun q => spot z k s ((n + q.1 : ℕ) : ℤ) q.2 0

/-- The second transverse legs and the ends. -/
def fanCube (z : Site) (k : Fin 3) (s : ℤ) (n : ℕ) : Finset Site :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).image fun q =>
    spot z k s ((n + q.1 : ℕ) : ℤ) q.2.1 q.2.2

/-- The mean number of visits of the paths. -/
def fanWeight (z : Site) (k : Fin 3) (s : ℤ) (n : ℕ) (y : Site) : ℝ :=
  (if y ∈ fanLine z k s n then 1 else 0) + (if y ∈ fanPlate z k s n then (n:ℝ)⁻¹ else 0) +
    if y ∈ fanCube z k s n then ((n:ℝ) ^ 2)⁻¹ else 0

section Sum

variable (hs : s = 1 ∨ s = -1)
include hs

theorem sum_fanLine (g : Site → ℝ) : ∑ y ∈ fanLine z k s n, g y =
    ∑ j ∈ Finset.range (2 * n), g (spot z k s (j:ℤ) 0 0) :=
  Finset.sum_image fun a _ b _ h => by exact_mod_cast (spot_inj hs h).1

theorem sum_fanPlate (g : Site → ℝ) : ∑ y ∈ fanPlate z k s n, g y =
    ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range n, g (spot z k s ((n + l : ℕ) : ℤ) j 0) := by
  rw [fanPlate, Finset.sum_image fun a _ b _ h => ?_, Finset.sum_product]
  have h1 := spot_inj hs h
  exact Prod.ext (by have := h1.1; omega) (by exact_mod_cast h1.2.1)

theorem sum_fanCube (g : Site → ℝ) : ∑ y ∈ fanCube z k s n, g y =
    ∑ l ∈ Finset.range n, ∑ t ∈ Finset.range n, ∑ r ∈ Finset.range n,
      g (spot z k s ((n + l : ℕ) : ℤ) t r) := by
  rw [fanCube, Finset.sum_image fun a _ b _ h => ?_, Finset.sum_product]
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_product _ _ _
  · have h1 := spot_inj hs h
    exact Prod.ext (by have := h1.1; omega) (Prod.ext (by exact_mod_cast h1.2.1)
      (by exact_mod_cast h1.2.2))

theorem card_fanCube : (fanCube z k s n).card = n ^ 3 := by
  have h := sum_fanCube (z := z) (k := k) (n := n) hs fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at h
  have h1 : ((fanCube z k s n).card : ℝ) = (n ^ 3 : ℕ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h1

theorem fanCube_subset (z : Site) (k : Fin 3) (n : ℕ) : fanCube z k s n ⊆ move z (box (2 * n)) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_product, Finset.mem_range] at hq
  exact spot_mem hs (by rw [Nat.abs_cast]; omega) (by rw [Nat.abs_cast]; omega)
    (by rw [Nat.abs_cast]; omega)

theorem fanLine_subset (z : Site) (k : Fin 3) (n : ℕ) : fanLine z k s n ⊆ move z (box (2 * n)) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  have := Finset.mem_range.mp hq
  exact spot_mem hs (by rw [Nat.abs_cast]; omega) (by simp) (by simp)

theorem fanPlate_subset (z : Site) (k : Fin 3) (n : ℕ) : fanPlate z k s n ⊆ move z (box (2 * n)) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_product, Finset.mem_range] at hq
  exact spot_mem hs (by rw [Nat.abs_cast]; omega) (by rw [Nat.abs_cast]; omega) (by simp)

/-- Sums against the weights over any set which contains the paths. -/
theorem sum_fanWeight {A : Finset Site} (hA : move z (box (2 * n)) ⊆ A) (g : Site → ℝ) :
    ∑ y ∈ A, fanWeight z k s n y * g y = ∑ y ∈ fanLine z k s n, g y +
      (n:ℝ)⁻¹ * ∑ y ∈ fanPlate z k s n, g y + ((n:ℝ) ^ 2)⁻¹ * ∑ y ∈ fanCube z k s n, g y := by
  simp only [fanWeight, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr ((fanLine_subset hs z k n).trans hA),
    Finset.inter_eq_right.mpr ((fanPlate_subset hs z k n).trans hA),
    Finset.inter_eq_right.mpr ((fanCube_subset hs z k n).trans hA), Finset.mul_sum, Finset.mul_sum]

theorem sum_fanWeight_one (hn : 1 ≤ n) {A : Finset Site} (hA : move z (box (2 * n)) ⊆ A) :
    ∑ y ∈ A, fanWeight z k s n y = 4 * n := by
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_fanWeight (k := k) hs hA fun _ => 1
  rw [sum_fanLine hs, sum_fanPlate hs, sum_fanCube hs] at h
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at h
  rw [h]
  push_cast
  field_simp
  ring

end Sum

theorem fanWeight_nonneg (z : Site) (k : Fin 3) (s : ℤ) (n : ℕ) (y : Site) :
    0 ≤ fanWeight z k s n y := by
  unfold fanWeight
  positivity

theorem fanWeight_le (hn : 1 ≤ n) (z : Site) (k : Fin 3) (s : ℤ) (y : Site) :
    fanWeight z k s n y ≤ (if y ∈ fanLine z k s n then 1 else 0) + 2 / n := by
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (0:ℝ) < n := one_pos.trans_le hn1
  have h1 : (if y ∈ fanPlate z k s n then (n:ℝ)⁻¹ else 0) ≤ (n:ℝ)⁻¹ := by
    split
    · exact le_rfl
    · positivity
  have h2 : (if y ∈ fanCube z k s n then ((n:ℝ) ^ 2)⁻¹ else 0) ≤ (n:ℝ)⁻¹ := by
    split
    · exact inv_anti₀ hn0 (le_self_pow₀ hn1 two_ne_zero)
    · positivity
  have h3 : (2:ℝ) / n = (n:ℝ)⁻¹ + (n:ℝ)⁻¹ := by rw [← two_mul, div_eq_mul_inv]
  rw [fanWeight, h3]
  linarith only [h1, h2]

/-- The value at a site is paid by the weighted costs and the average over the ends. -/
theorem Drops.fan (h : Drops f w B) (hs : s = 1 ∨ s = -1) (hn : 1 ≤ n) (z : Site) (k : Fin 3)
    {A : Finset Site} (hA : move z (box (2 * n)) ⊆ A) :
    f z ≤ 4 * n * B + ∑ y ∈ A, fanWeight z k s n y * w y +
      (∑ y ∈ fanCube z k s n, f y) / (n:ℝ) ^ 3 := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h1 (l t r : ℕ) (hl : l < n) (ht : t < n) (hr : r < n) : f z ≤ 4 * n * B +
      ∑ y ∈ fanLine z k s n, w y + ∑ j ∈ Finset.range n, w (spot z k s ((n + l : ℕ) : ℤ) j 0) +
        ∑ j ∈ Finset.range n, w (spot z k s ((n + l : ℕ) : ℤ) t j) +
          f (spot z k s ((n + l : ℕ) : ℤ) t r) := by
    have e1 := h.walk (fun m : ℕ => spot z k s (m:ℤ) 0 0) (fun m => by
      push_cast; exact step_axis hs z k m 0 0) (n + l)
    have e2 := h.walk (fun m : ℕ => spot z k s ((n + l : ℕ) : ℤ) (m:ℤ) 0) (fun m => by
      push_cast; exact step_left z k s _ m 0) t
    have e3 := h.walk (fun m : ℕ => spot z k s ((n + l : ℕ) : ℤ) (t:ℤ) (m:ℤ)) (fun m => by
      push_cast; exact step_right z k s _ t m) r
    simp only [Nat.cast_zero, spot_zero] at e1 e2 e3
    have hmono {a b : ℕ} (hab : a ≤ b) (g : ℕ → Site) :
        ∑ i ∈ Finset.range a, w (g i) ≤ ∑ i ∈ Finset.range b, w (g i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => h.cost _
    have e4 := hmono (show n + l ≤ 2 * n by omega) fun j => spot z k s (j:ℤ) 0 0
    have e5 := hmono ht.le fun j => spot z k s ((n + l : ℕ) : ℤ) (j:ℤ) 0
    have e6 := hmono hr.le fun j => spot z k s ((n + l : ℕ) : ℤ) (t:ℤ) (j:ℤ)
    have e7 : ((n + l : ℕ) + t + r : ℝ) * B ≤ 4 * n * B := by
      refine mul_le_mul_of_nonneg_right ?_ h.bond
      exact_mod_cast (show n + l + t + r ≤ 4 * n by omega)
    rw [sum_fanLine hs]
    linarith only [e1, e2, e3, e4, e5, e6, e7]
  have h2 := Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun t ht => Finset.sum_le_sum
    fun r hr => h1 l t r (Finset.mem_range.mp hl) (Finset.mem_range.mp ht) (Finset.mem_range.mp hr)
  rw [sum_fanWeight hs hA, sum_fanPlate hs, sum_fanCube hs, sum_fanCube hs]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  have h3 : (0:ℝ) < n ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  refine Eq.trans_le (by ring) (h2.trans_eq ?_)
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
