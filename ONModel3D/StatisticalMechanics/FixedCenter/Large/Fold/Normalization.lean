module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Seam

/-! The change of the untwisted partition function,
uniform-phase-diagram/center/frequency.md, section 3. Only the bonds which leave
the last diagonal layer are different. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

section Partition

variable {T : Type} [AddCommGroup T] [Fintype T] {M : ℕ} {B : Type} [Fintype B]

theorem partition_eq (e : Fin M × B ≃ T) (β : ℝ) (p : Site →+ T) :
    partition (action (N := N) β p) = ∫ τ, Real.exp (action β p (unroll e τ))
      ∂Measure.pi fun _ : Fin M => prior B N := by
  have hm := measurePreserving_unroll (N := N) e
  have hi := integral_map (μ := Measure.pi fun _ : Fin M => prior B N) (f := fun σ : T → Spin N => Real.exp (action β p σ))
    hm.measurable.aemeasurable
    (continuous_const.mul (continuous_torusEnergy N p)).rexp.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi

omit [AddCommGroup T] [Fintype T] [Fintype B] in
theorem continuous_unroll (e : Fin M × B ≃ T) : Continuous (unroll (N := N) e) :=
  continuous_pi fun x => (continuous_apply (e.symm x).2).comp (continuous_apply (e.symm x).1)

/-- Two quotients with charts over the same layers whose energies differ by a
bounded amount have comparable partition functions. -/
theorem partition_le {T' : Type} [AddCommGroup T'] [Fintype T'] (e : Fin M × B ≃ T)
    (e' : Fin M × B ≃ T') {β c : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) (p' : Site →+ T')
    (h : ∀ τ : Fin M → B → Spin N,
      torusEnergy p' (unroll e' τ) ≤ torusEnergy p (unroll e τ) + c) :
    partition (action (N := N) β p') ≤ Real.exp (β * c) * partition (action (N := N) β p) := by
  rw [partition_eq e, partition_eq e', ← integral_const_mul]
  have hc {S : Type} [AddCommGroup S] [Fintype S] (f : Fin M × B ≃ S) (r : Site →+ S) :
      Continuous fun τ : Fin M → B → Spin N => Real.exp (action β r (unroll f τ)) :=
    ((continuous_const.mul (continuous_torusEnergy N r)).comp (continuous_unroll f)).rexp
  refine integral_mono ((hc e' p').integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (hc e p)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun τ => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (h τ) hβ
  unfold action
  linarith only [this]

end Partition

variable {n h : ℕ} [NeZero n] [NeZero h] [NeZero (2 * h)]

theorem inner_le_one (s t : Spin N) : ⟪s.val, t.val⟫_ℝ ≤ 1 := by
  have h := real_inner_le_norm s.val t.val
  rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h

theorem neg_one_le_inner (s t : Spin N) : -1 ≤ ⟪s.val, t.val⟫_ℝ := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm s.val t.val)
  rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h

theorem energy_skew_le (hn : 2 * h ∣ n) (τ : Fin (2 * h) → ZMod n × ZMod (2 * h) → Spin N) :
    torusEnergy (skewMap n h (2 * h)) (unroll (straightChart hn) τ) ≤
      torusEnergy (prismMap n (2 * h)) (unroll (diagonalChart hn) τ) + 4 * (n * (2 * h)) := by
  have hu (l : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      unroll (straightChart hn) τ (straightChart hn (l, b)) = τ l b := by
    simp only [unroll, Equiv.symm_apply_apply]
  have hd (l : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      unroll (diagonalChart hn) τ (diagonalChart hn (l, b)) = τ l b := by
    simp only [unroll, Equiv.symm_apply_apply]
  have h0 (k : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      diagonalChart hn (k, b) + prismMap n (2 * h) (Pi.single 0 1) =
        diagonalChart hn (k + 1, (b.1 + 1, b.2)) := by
    simp only [diagonalChart, prismMap_zero, Equiv.coe_fn_mk, Prod.mk_add_mk, add_zero,
      map_add, map_one, add_sub_add_right_eq_sub]
  have h1 (k : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      diagonalChart hn (k, b) + prismMap n (2 * h) (Pi.single 1 1) =
        diagonalChart hn (k + 1, b) := by
    simp only [diagonalChart, prismMap_one, finEquiv_add_one, Equiv.coe_fn_mk, Prod.mk_add_mk,
      add_zero]
    rw [sub_add_eq_add_sub]
  have h2 (k : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      diagonalChart hn (k, b) + prismMap n (2 * h) (Pi.single 2 1) =
        diagonalChart hn (k, (b.1, b.2 + 1)) := by
    simp [diagonalChart, prismMap_two]
  let last : Fin (2 * h) := ⟨2 * h - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩
  have hb (k : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
      (∑ d : Fin 3, ⟪(unroll (straightChart hn) τ (straightChart hn (k, b))).val,
        (unroll (straightChart hn) τ
          (straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single d 1))).val⟫_ℝ) ≤
      (∑ d : Fin 3, ⟪(unroll (diagonalChart hn) τ (diagonalChart hn (k, b))).val,
        (unroll (diagonalChart hn) τ
          (diagonalChart hn (k, b) + prismMap n (2 * h) (Pi.single d 1))).val⟫_ℝ) +
        if k = last then 4 else 0 := by
    simp only [Fin.sum_univ_three, h0, h1, h2, straightChart_two, hu, hd]
    by_cases hk : (k : ℕ) + 1 < 2 * h
    · have hne : k ≠ last := fun he => by
        rw [he] at hk
        change 2 * h - 1 + 1 < 2 * h at hk
        omega
      rw [straightChart_zero hn hk, straightChart_one hn hk, hu, hu, ite_eq_right hne, add_zero]
    · have he : k = last := Fin.ext (by
        change (k : ℕ) = 2 * h - 1
        have := k.2
        omega)
      rw [ite_eq_left he]
      have a0 := inner_le_one (τ k b) (unroll (straightChart hn) τ
        (straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single 0 1)))
      have a1 := inner_le_one (τ k b) (unroll (straightChart hn) τ
        (straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single 1 1)))
      have b0 := neg_one_le_inner (τ k b) (τ (k + 1) (b.1 + 1, b.2))
      have b1 := neg_one_le_inner (τ k b) (τ (k + 1) b)
      linarith only [a0, a1, b0, b1]
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hb k b
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hs
  unfold torusEnergy
  rw [← (straightChart hn).sum_comp, ← (diagonalChart hn).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine hs.trans_eq ?_
  push_cast
  ring

/-- The cost of the seam between the prism and the skew quotient. -/
theorem partition_skew_le {β : ℝ} (hβ : 0 ≤ β) (hn : 2 * h ∣ n) :
    partition (action (N := N) β (skewMap n h (2 * h))) ≤
      Real.exp (β * (4 * (n * (2 * h)))) *
        partition (action (N := N) β (prismMap n (2 * h))) :=
  partition_le (diagonalChart hn) (straightChart hn) hβ _ _ (energy_skew_le hn)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
