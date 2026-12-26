module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Factor

/-! Pairing the two merged tables obtained by swapping the counts.
The factorial weight is invariant and the intensity favors allocating
more copies to the stronger bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open scoped Classical

private theorem pair_pow {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) {r s : ℕ} (h : r ≤ s) :
    a^s * b^r ≤ a^r * b^s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hc := ha.trans hb
  rw [pow_add, pow_add, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb d) (by positivity) |>.trans_eq
    (by ring)

private theorem prod_pair (h : k ≠ c) (f : E → ℝ) :
    ∏ e, f e = f k * f c * ∏ e ∈ (univ.erase k).erase c, f e := by
  rw [← mul_prod_erase _ _ (mem_univ k),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ c⟩), mul_assoc]

theorem intensity_le (h : k ≠ c) (hJ : ∀ e, 0 ≤ J e) (hs : J k ≤ J c)
    (hn : n k ≤ n c) :
    Merge.intensity J (swap k c n) ≤ Merge.intensity J n := by
  have hf : ∏ e, ((swap k c n e).factorial : ℝ) = ∏ e, ((n e).factorial : ℝ) :=
    Equiv.prod_comp (Equiv.swap k c) fun e => ((n e).factorial : ℝ)
  rw [Merge.intensity, Merge.intensity, XY.Current.weight, XY.Current.weight,
    prod_div_distrib, prod_div_distrib, hf]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [prod_pair h, prod_pair h (fun e => (J e / 2) ^ n e), swap_k, swap_c]
  have he (e : E) (he : e ∈ (univ.erase k).erase c) : swap k c n e = n e :=
    congrArg n (Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp he).2).1
      (mem_erase.mp he).1)
  rw [prod_congr (s₁ := (univ.erase k).erase c) rfl
    (fun e he' => congrArg ((J e / 2) ^ ·) (he e he'))]
  exact mul_le_mul_of_nonneg_right
    (pair_pow (div_nonneg (hJ _) zero_le_two) (by linarith only [hs]) hn)
    (prod_nonneg fun e _ => pow_nonneg (div_nonneg (hJ _) zero_le_two) _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
