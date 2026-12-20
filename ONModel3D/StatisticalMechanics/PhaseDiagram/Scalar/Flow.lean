module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Moving a dyadic block along each of the three coordinate axes,
continuity/scalar-variance/signal.md, lines 63–71. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flow

open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse (Cell site site_injective)

def total (g : Site →₀ ℝ) (n : ℕ) (x : Site) : ℝ :=
  ∑ i : Cell n, g (x + site n i)

def gradient (g : Site →₀ ℝ) (z : Site) : ℝ :=
  ∑ d : Fin 3, |g z - g (z + Pi.single d 1)|

def charge (g : Site →₀ ℝ) (S : Finset Site) (x : Site) (n : ℕ) : ℝ :=
  ∑ z ∈ S, if dist x z ≤ 2 * (2:ℝ)^n then gradient g z else 0

theorem gradient_nonneg (g : Site →₀ ℝ) (z : Site) : 0 ≤ gradient g z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem charge_nonneg (g : Site →₀ ℝ) (S : Finset Site) (x : Site) (n : ℕ) :
    0 ≤ charge g S x n :=
  Finset.sum_nonneg fun z _ => ite_nonneg (gradient_nonneg g z) le_rfl

theorem sum_bound (n : ℕ) (y : Site) {S : Finset Site} {f F : Site → ℝ}
    (hs : ∀ z, f z ≠ 0 → z ∈ S) (hf : ∀ z, 0 ≤ F z)
    (h : ∀ i : Cell n, f (y + site n i) ≤ F (y + site n i)) :
    (∑ i : Cell n, f (y + site n i)) ≤ ∑ z ∈ S, F z := by
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_injOn (fun i => y + site n i)
    (fun i _ j _ he => site_injective n (add_left_cancel he)) ?_
    (fun i _ => h i) (fun z _ _ => hf z)
  exact Finset.image_subset_iff.mpr fun i hi => hs _ (Finset.mem_filter.mp hi).2

private theorem near (n : ℕ) (x y : Site) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ (2:ℤ)^n)
    (i : Cell n) : dist x (x + y + site n i) ≤ 2 * (2:ℝ)^n := by
  rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Pi.add_apply, Int.norm_eq_abs, abs_le]
  have hi : ((i j).val:ℤ) < (2:ℤ)^n := by exact_mod_cast (i j).isLt
  have := hy j
  change -(2 * (2:ℝ)^n) ≤ ((y j + (i j).val : ℤ) : ℝ) ∧
    ((y j + (i j).val : ℤ) : ℝ) ≤ 2 * (2:ℝ)^n
  have ha : -(2 * (2:ℤ)^n) ≤ y j + (i j).val ∧
      y j + (i j).val ≤ 2 * (2:ℤ)^n := by omega
  exact_mod_cast ha

variable {g : Site →₀ ℝ} {S : Finset Site}
    (hs : ∀ z : Site, ∀ d : Fin 3, g z ≠ g (z + Pi.single d 1) → z ∈ S)

include hs in
private theorem step (x : Site) (n : ℕ) (y : Site) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ (2:ℤ)^n)
    (d : Fin 3) :
    |total g n (x+y) - total g n (x+y+Pi.single d 1)| ≤ charge g S x n := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_bound n (x+y) (S := S) (f := fun z => |g z - g (z + Pi.single d 1)|)
    (F := fun z => if dist x z ≤ 2 * (2:ℝ)^n then gradient g z else 0)
    (fun z hz => hs z d (sub_ne_zero.mp (abs_ne_zero.mp hz)))
    (fun z => ite_nonneg (gradient_nonneg g z) le_rfl) (fun i => by
      rw [ite_eq_left (near n x y hy i)]
      exact Finset.single_le_sum (f := fun j => |g (x+y+site n i) -
        g (x+y+site n i + Pi.single j 1)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [add_right_comm (x+y) (Pi.single d 1) (site n i)]

theorem telescope (f : ℕ → ℝ) (n : ℕ) {b : ℝ}
    (h : ∀ j < n, |f j - f (j+1)| ≤ b) : |f 0 - f n| ≤ n*b := by
  rw [← Finset.sum_range_sub' f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range n) (fun j hj => h j (Finset.mem_range.mp hj))

include hs in
private theorem axis (x : Site) (n : ℕ) (y : Site) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ (2:ℤ)^n)
    (d : Fin 3) (hd : y d = 0) (r : ℕ) (hr : r ≤ 2^n) :
    |total g n (x+y) - total g n (x+(y+Pi.single d (r:ℤ)))| ≤
      (2:ℝ)^n * charge g S x n := by
  let f (j : ℕ) := total g n (x + (y + Pi.single d (j:ℤ)))
  have hf : f 0 = total g n (x+y) := by simp [f]
  rw [← hf]
  refine (telescope f r ?_).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr) (charge_nonneg ..))
  intro j hj
  have hle : (j:ℤ) ≤ 2^n := by exact_mod_cast hj.le.trans hr
  have hu (i : Fin 3) : 0 ≤ (y + Pi.single d (j:ℤ) : Site) i ∧
      (y + Pi.single d (j:ℤ) : Site) i ≤ (2:ℤ)^n := by
    by_cases hi : i = d
    · subst i
      simpa only [Pi.add_apply, Pi.single_eq_same, hd, zero_add] using
        And.intro (Int.natCast_nonneg j) hle
    · simpa [hi] using hy i
  unfold f
  rw [Nat.cast_add, Nat.cast_one, Pi.single_add]
  simpa only [add_assoc] using step hs x n _ hu d

include hs in
theorem total_shift (x : Site) (n : ℕ) (v : Site) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ (2:ℤ)^n) :
    |total g n x - total g n (x+v)| ≤ 3 * ((2:ℝ)^n * charge g S x n) := by
  let u (m : ℕ) : Site := fun j => if j.val < m then v j else 0
  let f (m : ℕ) := total g n (x+u m)
  have h0 : u 0 = 0 := by ext; simp [u]
  have h3 : u 3 = v := by funext j; exact ite_eq_left j.isLt
  have ht (m : ℕ) (hm : m < 3) : |f m - f (m+1)| ≤ (2:ℝ)^n * charge g S x n := by
    let d : Fin 3 := ⟨m,hm⟩
    have hu (j) : 0 ≤ u m j ∧ u m j ≤ (2:ℤ)^n := by
      unfold u
      split
      · exact hv j
      · exact ⟨le_rfl, by positivity⟩
    have hd : u m d = 0 := by simp [u,d]
    have hle : (v d).toNat ≤ 2^n := by
      have ht : v d ≤ ((2^n:ℕ):ℤ) := by simpa using (hv d).2
      exact Int.toNat_le.mpr ht
    have he : u (m+1) = u m + Pi.single d ((v d).toNat:ℤ) := by
      funext j
      by_cases hj : j = d
      · subst j
        rw [Pi.add_apply, hd, zero_add, Pi.single_eq_same, Int.toNat_of_nonneg (hv d).1]
        exact ite_eq_left (Nat.lt_succ_self m)
      · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        have hiff : j.val < m+1 ↔ j.val < m := by omega
        simp [hj,u,hiff]
    unfold f
    rw [he]
    exact axis hs x n _ hu d hd _ hle
  simpa only [f, h0, h3, add_zero, Nat.cast_ofNat] using telescope f 3 ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flow
end
