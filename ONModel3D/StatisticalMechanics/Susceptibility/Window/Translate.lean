module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Length
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Cancellation

/-! Summing over the origin of the two time hats charges each first visit
at most 11n times. The second visit must be in the same band and within 10n
of the first in time. No invariance of the marked path distribution is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)} {φ : ZMod L.val → ℝ}

def strip (H : Finset (Cube L)) (n : ℕ) (x : Cube L) : Finset (Cube L) :=
  H.filter fun y => level (y 2 - x 2) ≤ 10*n

theorem region_subset {d : ZMod L.val} {x : Cube L} (hx : x ∈ region H n d) :
    region H n d ⊆ strip H n x := by
  intro y hy
  obtain ⟨_,ht⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hu⟩ := Finset.mem_filter.mp hy
  have h₀ := level_sub_le (y 2 + d) (x 2 + d)
  rw [add_sub_add_right_eq_sub] at h₀
  exact Finset.mem_filter.mpr ⟨hy, by omega⟩

theorem sum_region (hn : 0 < n) (H : Finset (Cube L)) (f : Cube L → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ d, ∑ x ∈ region H n d, f x ≤ 11*(n : ℝ) * ∑ x ∈ H, f x := by
  simp only [region, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf x)
  exact_mod_cast (card_shift_le (x 2) (5*n)).trans (by omega : 2*(5*n)+1 ≤ 11*n)

theorem sum_region_pair (hn : 0 < n) (H : Finset (Cube L)) (f : Cube L → Cube L → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) :
    ∑ d, ∑ x ∈ region H n d, ∑ y ∈ region H n d, f x y ≤
      11*(n : ℝ) * ∑ x ∈ H, ∑ y ∈ strip H n x, f x y := by
  apply le_trans _ (sum_region hn H (fun x => ∑ y ∈ strip H n x, f x y)
    (fun x => Finset.sum_nonneg fun y _ => hf x y))
  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun x hx => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (region_subset hx) fun y _ _ => hf x y

theorem average (hn : 0 < n) (hL : 2*n ≤ L.val) (h : Band n A H φ) (P : Walk L) :
    (∑ d, P.line (mask (a n) d φ) * P.line (mask (c n) d φ)) / mass L.val n ≤
      88*A^2 * ((n : ℝ)^2 * (∑ x ∈ H, P.legs x) + ∑ x ∈ H, ∑ y ∈ strip H n x,
        P.visit x * P.visit y * (weight n (radius (y-x)))^2) := by
  rw [div_le_iff₀ (mass_pos _ hn), mass_eq hn hL]
  apply (Finset.sum_le_sum (s := Finset.univ) fun d _ => pair_le hn h d P).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := sum_region hn H P.legs P.legs_nonneg
  have h₂ := sum_region_pair hn H
    (fun x y => P.visit x * P.visit y * (weight n (radius (y-x)))^2)
    (fun x y => mul_nonneg (mul_nonneg (P.visit_nonneg x) (P.visit_nonneg y)) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (n : ℝ))) h₂)
    (by positivity : 0 ≤ 8*A^2)).trans
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
