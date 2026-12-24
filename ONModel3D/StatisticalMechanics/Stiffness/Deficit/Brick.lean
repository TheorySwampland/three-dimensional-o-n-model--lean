module

public import ONModel3D.Definition.SpinSpectrum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Rectangular blocks of lattice sites. A block with one doubled side consists
of the block and its adjacent copy, and a sum of a function of the time
coordinate factorizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

variable {a : Fin 3 → ℕ} {b : Fin 3}


/-- The block of sites with the side lengths `a`. -/
def brick (a : Fin 3 → ℕ) : Finset Site := Fintype.piFinset fun k => Finset.Ico (0:ℤ) (a k)

theorem mem_brick {x : Site} : x ∈ brick a ↔ ∀ k, 0 ≤ x k ∧ x k < a k := by
  simp [brick]

theorem card_brick (a : Fin 3 → ℕ) : (brick a).card = ∏ k, a k := by
  simp [brick, Fintype.card_piFinset]

/-- The block with one doubled side. -/
def double (a : Fin 3 → ℕ) (b : Fin 3) : Fin 3 → ℕ := Function.update a b (2 * a b)

/-- The displacement to the adjacent block. -/
def side (a : Fin 3 → ℕ) (b : Fin 3) : Site := Pi.single b (a b : ℤ)

theorem sum_double (a : Fin 3 → ℕ) (b : Fin 3) (f : Site → ℝ) :
    ∑ x ∈ brick (double a b), f x = ∑ x ∈ brick a, f x + ∑ x ∈ brick a, f (x + side a b) := by
  classical
  have hs (x : Site) (k : Fin 3) (hk : k ≠ b) : (x + side a b) k = x k := by simp [side, hk]
  have hb (x : Site) : (x + side a b) b = x b + a b := by simp [side]
  have hd (k : Fin 3) (hk : k ≠ b) : double a b k = a k := Function.update_of_ne hk _ _
  have hd' : double a b b = 2 * a b := Function.update_self _ _ _
  have hi : Function.Injective fun x : Site => x + side a b := add_left_injective _
  have h1 : Disjoint (brick a) ((brick a).image fun x => x + side a b) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y, h0, rfl⟩ := Finset.mem_image.mp hy
    have h2 := (mem_brick.mp hx b).2
    have h3 := (mem_brick.mp h0 b).1
    rw [hb] at h2
    omega
  have h2 : brick (double a b) = brick a ∪ (brick a).image fun x => x + side a b := by
    ext x
    rw [Finset.mem_union]
    constructor
    · intro hx
      have hx := mem_brick.mp hx
      by_cases hc : x b < a b
      · refine .inl (mem_brick.mpr fun k => ?_)
        by_cases hk : k = b
        · subst hk
          exact ⟨(hx k).1, hc⟩
        · have := hx k
          rwa [hd k hk] at this
      · refine .inr (Finset.mem_image.mpr ⟨x - side a b, mem_brick.mpr fun k => ?_,
          sub_add_cancel _ _⟩)
        have h3 := hx k
        have h4 : x k = (x - side a b + side a b) k := by rw [sub_add_cancel]
        by_cases hk : k = b
        · subst hk
          rw [hb] at h4
          rw [hd'] at h3
          push_cast at h3
          omega
        · rw [hs _ k hk] at h4
          rw [hd k hk] at h3
          omega
    · rintro (hx | hx)
      · refine mem_brick.mpr fun k => ?_
        have h3 := mem_brick.mp hx k
        by_cases hk : k = b
        · subst hk
          rw [hd']
          push_cast
          omega
        · rwa [hd k hk]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        refine mem_brick.mpr fun k => ?_
        have h3 := mem_brick.mp hy k
        by_cases hk : k = b
        · subst hk
          rw [hd', hb]
          push_cast
          omega
        · rwa [hd k hk, hs _ k hk]
  rw [h2, Finset.sum_union h1, Finset.sum_image hi.injOn]

/-- A sum over a block of a function of the time coordinate. -/
theorem sum_brick_time (a : Fin 3 → ℕ) (F : ℤ → ℝ) :
    ∑ x ∈ brick a, F (x 0) = (a 1 * a 2 : ℝ) * ∑ s ∈ Finset.range (a 0), F s := by
  classical
  have h1 := Finset.prod_univ_sum (fun k => Finset.Ico (0:ℤ) (a k))
    fun k s => if k = 0 then F s else 1
  simp only [Fin.prod_univ_three, ite_true, one_ne_zero, Fin.reduceEq, ite_false, mul_one,
    Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul] at h1
  have h2 : ∑ s ∈ Finset.Ico (0:ℤ) (a 0), F s = ∑ s ∈ Finset.range (a 0), F s := by
    refine (Finset.sum_nbij' (fun s : ℕ => (s : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_).symm <;>
      simp +contextual [Int.toNat_lt]
  rw [brick, ← h1, h2]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
