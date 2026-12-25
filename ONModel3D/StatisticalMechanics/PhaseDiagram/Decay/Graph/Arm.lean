module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Balance

/-! The arm masses along a segment of outer windows, replica/ward.md (2). The mass of
`k` arms from `p` to `W + t q` is a polynomial in `t` with nonnegative coefficients. If
its homogeneous form has no zero in the upper half planes, then the last coefficient
is at most the `k`-th power of the mean of the root parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open Polynomial Product

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {p W q : I → ℝ} {k : ℕ}

/-- The table of `k` positive labels `p` with `n` of the `k` negative labels moved to `q`. -/
def moved (u v : E → I) (J : E → ℝ) (i j : Fin N) (p : I → ℝ) (k : ℕ) (W q : I → ℝ) (n : ℕ) : ℝ :=
  table u v J i j (Multiset.replicate k p)
    (Multiset.replicate n q + Multiset.replicate (k - n) W)

/-- The homogeneous form of the arm mass in the two outer windows. -/
def form (u v : E → I) (J : E → ℝ) (i j : Fin N) (p : I → ℝ) (k : ℕ) (W q : I → ℝ)
    (x y : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (k + 1), ((k.choose n * moved u v J i j p k W q n : ℝ) : ℂ) *
    (y ^ n * x ^ (k - n))

theorem moved_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hW : 0 ≤ W) (hq : 0 ≤ q)
    (n : ℕ) : 0 ≤ moved u v J i j p k W q n := by
  refine table_nonneg hij hJ (fun f hf => (Multiset.eq_of_mem_replicate hf) ▸ hp) fun f hf => ?_
  rcases Multiset.mem_add.mp hf with hf | hf
  · exact (Multiset.eq_of_mem_replicate hf) ▸ hq
  · exact (Multiset.eq_of_mem_replicate hf) ▸ hW

theorem form_homogeneous (x y c : ℂ) :
    form u v J i j p k W q (c * x) (c * y) = c ^ k * form u v J i j p k W q x y := by
  rw [form, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have he : c ^ k = c ^ n * c ^ (k - n) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  rw [he, mul_pow, mul_pow]
  ring

/-- A real first variable is reached by a common rotation of both variables. -/
theorem form_ne_zero
    (hs : ∀ x y : ℂ, 0 < x.im → 0 < y.im → form u v J i j p k W q x y ≠ 0) {z : ℂ}
    (hz : 0 < z.im) : form u v J i j p k W q 1 z ≠ 0 := by
  have ho : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ((1 + e * Complex.I) * z).im := by
    have hc : Continuous fun e : ℝ => ((1 + e * Complex.I) * z).im := by fun_prop
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hz)))
  obtain ⟨e, h1, h2⟩ := (ho.and self_mem_nhdsWithin).exists
  intro h0
  refine hs ((1 + e * Complex.I) * 1) ((1 + e * Complex.I) * z) (by simpa using h2) h1 ?_
  rw [form_homogeneous, h0, mul_zero]

/-- The arm mass of `q` against the share of one end, for a stable form. -/
theorem arm_le_of_stable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hW : 0 ≤ W) (hq : 0 ≤ q)
    (hk : 1 ≤ k) (hA : 0 < arm u v J i j p k W)
    (hs : ∀ x y : ℂ, 0 < x.im → 0 < y.im → form u v J i j p k W q x y ≠ 0) :
    arm u v J i j p k q / arm u v J i j p k W ≤ share u v J i j p k W q ^ k := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have harm (h : I → ℝ) : arm u v J i j p k h =
      table u v J i j (Multiset.replicate k p) (Multiset.replicate k h) / k.factorial := by
    simp [arm, mass]
  have hT0 : moved u v J i j p k W q 0 = k.factorial * arm u v J i j p k W := by
    rw [harm, mul_div_cancel₀ _ hf.ne']
    simp [moved]
  have hTk : moved u v J i j p k W q k = k.factorial * arm u v J i j p k q := by
    rw [harm, mul_div_cancel₀ _ hf.ne']
    simp [moved]
  let A : ℝ[X] := ∑ n ∈ Finset.range (k + 1), monomial n (k.choose n * moved u v J i j p k W q n)
  have hco (n : ℕ) (hn : n ≤ k) : A.coeff n = k.choose n * moved u v J i j p k W q n := by
    simp only [A, finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      fun b _ hb => by simp [coeff_monomial, hb]]
    simp [coeff_monomial]
  have hdeg : A.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun n hn =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hn (n : ℕ) : 0 ≤ A.coeff n := by
    rcases le_or_gt n k with h | h
    · rw [hco n h]
      exact mul_nonneg (Nat.cast_nonneg _) (moved_nonneg hij hJ hp hW hq n)
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h)]
  have h0 : A.coeff 0 = k.factorial * arm u v J i j p k W := by
    rw [hco 0 (Nat.zero_le _), hT0, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hpos : 0 < A.coeff 0 := h0 ▸ mul_pos hf hA
  have hz (z : ℂ) (hz : 0 < z.im) : aeval z A ≠ 0 := by
    have he : aeval z A = form u v J i j p k W q 1 z := by
      simp only [A, map_sum, aeval_monomial, form, one_pow, mul_one]
      rfl
    rw [he]
    exact form_ne_zero hs hz
  have h := coeff_le hpos hn hdeg hk hz
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : A.coeff 1 / (k * A.coeff 0) = share u v J i j p k W q := by
    rw [hco 1 hk, hco 0 (Nat.zero_le _), Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one,
      one_mul, mul_div_mul_left _ _ hk0]
    simp [share, moved]
  rwa [h1, h0, hco k le_rfl, Nat.choose_self, Nat.cast_one, one_mul, hTk,
    mul_div_mul_left _ _ hf.ne'] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
