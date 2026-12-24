module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Reverse

/-! Three foldings compare the constant table on the prism with the alternating
table on the skew quotient, uniform-phase-diagram/center/frequency.md, section
1, and continuity/fold-spectrum.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {n m K L L' : ℕ} [NeZero n] [NeZero (2 * m * K)] [NeZero (m * K)]

/-- The exponent of one step of the folded ring. -/
def folded (β : ℝ) (i j : Fin N) (L L' : ℕ) (t : ℝ) (c k : ℕ)
    (x y : ZMod n × ZMod (2 * m * K) → Spin N) : ℂ :=
  if Even (k / K) then forward β i j (content L L' t ((c * K + k % K : ℕ) : ℤ)) x y
  else backward β i j (content L L' t ((c * K + (K - 1 - k % K) : ℕ) : ℤ)) x y

omit [NeZero (m * K)] in
theorem fold_forward (β : ℝ) (i j : Fin N) (t : ℝ) (c k : ℕ)
    (x y : ZMod n × ZMod (2 * m * K) → Spin N) :
    fold (fun k x y => Complex.exp (forward β i j (content L L' t (k : ℤ)) x y)) K c k x y =
      Complex.exp (folded β i j L L' t c k x y) := by
  unfold fold folded
  split_ifs
  · rfl
  · rw [← star_forward]
    exact (Complex.exp_conj _).symm

/-- The bonds which leave a layer of the skew quotient. -/
theorem sum_skew (hK : 0 < K) (hn : 2 * m * K ∣ n) (hL : 2 * L ∣ n)
    (hL' : 2 * L' ∣ 2 * m * K) (β : ℝ) (i j : Fin N) (t : ℝ) (c : ℕ)
    (τ : Fin (2 * m * K) → ZMod n × ZMod (2 * m * K) → Spin N) (k : Fin (2 * m * K)) :
    (∑ b, ∑ d : Fin 3, bond β i j
      (t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K) (skewChart hn c (k, b), d))
      (unroll (skewChart hn c) τ (skewChart hn c (k, b)))
      (unroll (skewChart hn c) τ
        (skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single d 1)))) =
      folded β i j L L' t c k (τ k) (τ (k + 1)) -
        (((rung β (τ k) + rung β (τ (k + 1))) / 2 : ℝ) : ℂ) + (rung β (τ k) : ℂ) := by
  have hu (l : Fin (2 * m * K)) (b : ZMod n × ZMod (2 * m * K)) :
      unroll (skewChart hn c) τ (skewChart hn c (l, b)) = τ l b := by
    simp only [unroll, Equiv.symm_apply_apply]
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib, skewChart_add_two, hu]
  by_cases he : Even ((k : ℕ) / K)
  · have h2 : (2 : Fin 3) ≠ 0 := by decide
    simp only [folded, ite_eq_left he, forward, table_even hK hn hL hL' c k _ he, ite_true,
      ite_eq_right one_ne_zero, ite_eq_right h2, skewChart_add_zero_of_even hK hn c k _ he,
      skewChart_add_one_of_even hK hn c k _ he, hu, bond_zero β i j (τ k _) (τ k _), rung,
      Finset.sum_add_distrib, Complex.ofReal_sum]
    ring
  · let r : ZMod n × ZMod (2 * m * K) ≃ ZMod n × ZMod (2 * m * K) :=
      (Equiv.addRight (1 : ZMod n)).prodCongr (Equiv.refl _)
    have h2 : (2 : Fin 3) ≠ 1 := by decide
    have h0 (b : ZMod n × ZMod (2 * m * K)) (d : Fin 3) (hd : d ≠ 1) :
        t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K)
          (skewChart hn c (k, b), d) = 0 := by
      have h := table_odd (L := L) (L' := L') hK hn hL hL' c k (b.1 - 1, b.2) he t d
      rwa [sub_add_cancel, ite_eq_right hd] at h
    have h1 : (∑ b, bond β i j
        (t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K)
          (skewChart hn c (k, b), 1)) (τ k b) (unroll (skewChart hn c) τ
            (skewChart hn c (k, b) + skewMap n (m * K) (2 * m * K) (Pi.single 1 1)))) =
        ∑ b, bond β i j (content L L' t ((c * K + (K - 1 - (k : ℕ) % K) : ℕ) : ℤ) b)
          (τ k (b.1 + 1, b.2)) (τ (k + 1) b) := by
      rw [← r.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hr : r b = (b.1 + 1, b.2) := rfl
      rw [hr, table_odd hK hn hL hL' c k b he, ite_eq_left rfl,
        skewChart_add_one_of_odd hK hn c k b he, hu]
    rw [h1]
    simp only [folded, ite_eq_right he, backward, h0 _ 0 zero_ne_one, h0 _ 2 h2,
      skewChart_add_zero_of_odd hK hn c k _ he, hu, bond_zero β i j (τ k _) (τ k _), rung,
      Finset.sum_add_distrib, Complex.ofReal_sum]
    ring

/-- The skew quotient with the alternating table is the folded ring. -/
theorem twisted_skew_eq_loop (hK : 0 < K) (hn : 2 * m * K ∣ n) (hL : 2 * L ∣ n)
    (hL' : 2 * L' ∣ 2 * m * K) (β : ℝ) (i j : Fin N) (t : ℝ) (c : ℕ) :
    twisted β (skewMap n (m * K) (2 * m * K)) i j
      (fun e => t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K) e) =
      loop (prior (ZMod n × ZMod (2 * m * K)) N) (2 * m * K)
        (fold (fun k x y => Complex.exp (forward β i j (content L L' t (k : ℤ)) x y)) K c) := by
  rw [twisted_eq_loop (skewChart hn c) β _ i j _ (folded β i j L L' t c)]
  · refine congrArg (loop _ _) (funext fun k => funext fun x => funext fun y => ?_)
    exact (fold_forward β i j t c k x y).symm
  · intro τ
    rw [exponent, ← (skewChart hn c).sum_comp, Fintype.sum_prod_type]
    simp only [sum_skew hK hn hL hL' β i j t c τ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Complex.ofReal_sum, sum_half (fun k => rung β (τ k)), Complex.ofReal_sum,
      sub_add_cancel]

/-- The comparison of twisted partition functions after all foldings. -/
theorem norm_uniform_le_skew {β : ℝ} (hβ : 0 ≤ β) (i j : Fin N) (hK : 0 < K) (hn : 2 * m * K ∣ n)
    (hL : 2 * L ∣ 2 * m * K) (hL' : 2 * L' ∣ 2 * m * K) (t : ℝ) :
    ‖twisted β (prismMap n (2 * m * K)) i j (fun e => t * uniform e)‖ ≤
      (twisted β (skewMap n (m * K) (2 * m * K)) i j
        (fun e => t * descend (skewMap n (m * K) (2 * m * K)) (alternating L L' K) e)).re := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne (m * K) (by rw [h, zero_mul])
  refine (norm_uniform_le_cross i j hβ hL hL' t).trans ?_
  rw [twisted_cross_eq_loop β i j hn hL L' t]
  obtain ⟨c, -, h⟩ := norm_loop_le (prior (ZMod n × ZMod (2 * m * K)) N) (L := K) hm
    (A := fun k x y => Complex.exp (forward β i j (content L L' t (k : ℤ)) x y))
    (fun k => Complex.continuous_exp.comp (continuous_forward β i j _))
  rwa [← twisted_skew_eq_loop hK hn (hL.trans hn) hL' β i j t c] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
