module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Combine
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The matrix inequality for Gaussian amplitudes with quadratic factors,
continuity/real-wick.md, lines 51–76, at second order in the signed field,
uniform-phase-diagram/center/sign.md, lines 48–56. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Finset Filter
open scoped Topology

section Trail

variable {ι : Type*} [DecidableEq ι]

theorem trail_congr {q : ι → ι → ℝ} {j : ι} {φ ψ : Finset ι → ℝ} {S : Finset ι}
    (h : ∀ T ⊆ S, φ T = ψ T) (i : ι) : trail q j φ S i = trail q j ψ S i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq q j ψ, h S subset_rfl]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [ih _ (card_erase_lt_of_mem hx) (fun T hT => h T (hT.trans (erase_subset _ _))) _ rfl]

theorem trail_zero (q : ι → ι → ℝ) (j : ι) (S : Finset ι) (i : ι) :
    trail q j (fun _ => (0:ℝ)) S i = 0 := by
  have h := trail_smul q j (0:ℝ) (fun _ => (1:ℝ)) S i
  simpa only [smul_eq_mul, zero_mul] using h

end Trail

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {d : V → ℝ}

section Blend

variable {ι : Type*}

omit [DecidableEq V] in
/-- Rank-one matrices seen through linear forms. -/
theorem blend_linear (L : List (V → ℝ)) (c : ι → V → ℝ) (s t : ι) :
    blend (L.map fun y s => linear (c s) y) s t = gram (blend L) (c s) (c t) := by
  induction L with
  | nil => simp [blend, gram]
  | cons y L ih =>
    rw [List.map_cons]
    simp only [blend, gram, linear, mul_add, add_mul, sum_add_distrib, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring

end Blend

section Average

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Quadratic factors of single spins leave the sign average. -/
theorem average_square_mul {c : ι → V → ℝ} {x : ι → V} {T : Finset ι}
    (hT : ∀ s ∈ T, c s = Pi.single (x s) 1) (f : (V → ℝ) → ℝ) (r : V → ℝ) :
    average J (fun ξ => (∏ s ∈ T, linear (c s) ξ ^ 2) * f ξ) r = square x T r * average J f r := by
  have h (s : V → ℤˣ) : ∏ t ∈ T, linear (c t) (signed s r) ^ 2 = square x T r :=
    prod_congr rfl fun t ht => by
      rw [hT t ht]
      have : linear (Pi.single (x t) 1) (signed s r) = signed s r (x t) := by
        simp [linear, Pi.single_apply]
      rw [this, signed_sq]
  simp only [average, h, mul_assoc, ← mul_sum, mul_div_assoc]

omit [DecidableEq V] [DecidableEq ι] in
theorem moment_square (x : ι → V) (T : Finset ι) (f : (V → ℝ) → ℝ) :
    moment d (id : V → V) ∅ (fun r => square x T r * f r) = moment d x T f := by
  simp only [moment, square, prod_empty, one_mul]

omit [DecidableEq ι] in
theorem moment_pos (hZ : Tame (rate J) (partition J))
    (hd : ∀ y, rate J y < d y) (x : ι → V) (T : Finset ι) : 0 < moment d x T (partition J) := by
  have hc : Continuous fun r : V → ℝ => bell (fun y => -d y) r * (square x T r * partition J r) :=
    (continuous_bell _).mul ((continuous_square x T).mul continuous_partition)
  have h0 : ∀ r : V → ℝ, 0 ≤ bell (fun y => -d y) r * (square x T r * partition J r) := fun r =>
    mul_nonneg (bell_pos _ r).le (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _)
      (partition_pos r).le)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := fun _ => 1) hc
    (integrable_moment hZ hd x T) h0 ?_
  have h1 : square x T (fun _ => 1) = 1 := by simp [square]
  rw [h1, one_mul]
  exact (mul_pos (bell_pos _ _) (partition_pos _)).ne'

end Average

/-- The matrix inequality under the integral over the amplitudes. -/
theorem moment_inequality (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) {a : V → ℝ} (v : V → ℝ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    {c : ι → V → ℝ} {x : ι → V} (hS : ∀ s ∈ S, c s = Pi.single (x s) 1) (hci : c i = a)
    (hcj : c j = a) (hc : ∀ s y, 0 ≤ c s y) :
    moment d x S (partition J) * moment d x S (crossing J a v) ≤
      moment d x S (average J fun ξ => linear a ξ * linear v ξ) ^ 2 := by
  obtain ⟨G, hG, L, hL, hLG⟩ := exists_inverse hJ hJ0 hd
  have hκ := rate_nonneg hJ0
  let L' (n : ℕ) : List (ι → ℝ) := (L n).map fun y s => linear (c s) y
  let C (s t : ι) : ℝ := gram G (c s) (c t)
  let c' (s : ι ⊕ ι) : V → ℝ := c (base s)
  let e (k : ℕ) (T : Finset (ι ⊕ ι)) : ℝ := expect J d (monomial c' v T k)
  have hL' : ∀ n, ∀ y ∈ L' n, ∀ s, 0 ≤ y s := by
    intro n y hy s
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact sum_nonneg fun w _ => mul_nonneg (hc s w) (hL n z hz w)
  have hLt : ∀ n, ∀ y ∈ L' n, y i = y j := by
    intro n y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    simp only [hci, hcj]
  have hC : ∀ s t, Tendsto (fun n => blend (L' n) s t) atTop (𝓝 (C s t)) := by
    intro s t
    simp only [L', blend_linear, C, gram]
    exact tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ =>
      ((hLG y z).const_mul _).mul_const _
  have hCs : ∀ s t, C s t = C t s := fun s t => tendsto_nhds_unique (hC s t) (by
    simpa only [blend_comm] using hC t s)
  have hlt (f : (V → ℝ) → ℝ) (T : Finset ι) (hT : T ⊆ S) :
      expect J d (fun ξ => (∏ s ∈ T, linear (c s) ξ ^ 2) * f ξ) = moment d x T (average J f) := by
    rw [expect, ← moment_square x T]
    congr 1
    funext r
    exact average_square_mul (fun s hs => hS s (hT hs)) f r
  have hm (T T' : Finset ι) (k : ℕ) : monomial c' v (T.disjSum T') k = fun ξ =>
      (∏ s ∈ T, linear (c s) ξ) * (∏ s ∈ T', linear (c s) ξ) * (linear v ξ ^ k / k.factorial) := by
    funext ξ
    rw [monomial, prod_disjSum]
    rfl
  have hs2 (T : Finset ι) (ξ : V → ℝ) : (∏ s ∈ T, linear (c s) ξ) * ∏ s ∈ T, linear (c s) ξ =
      ∏ s ∈ T, linear (c s) ξ ^ 2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun s _ => (sq _).symm
  have eF (k : ℕ) (T : Finset ι) (hT : T ⊆ S) : e k (T.disjSum T) =
      moment d x T (average J fun ξ => linear v ξ ^ k / k.factorial) := by
    simp only [e, hm, hs2]
    exact hlt _ T hT
  have eU (k : ℕ) : e k (S.disjSum (insert i S)) =
      moment d x S (average J fun ξ => linear a ξ * (linear v ξ ^ k / k.factorial)) := by
    rw [← hlt _ S subset_rfl]
    simp only [e, hm, prod_insert hi, hci]
    congr 1
    funext ξ
    rw [← hs2]
    ring
  have eA (k : ℕ) : e k ((insert i S).disjSum (insert i S)) = moment d x S
      (average J fun ξ => linear a ξ * (linear a ξ * (linear v ξ ^ k / k.factorial))) := by
    rw [← hlt _ S subset_rfl]
    simp only [e, hm, prod_insert hi, hci]
    congr 1
    funext ξ
    rw [← hs2]
    ring
  have hi' : i ∉ insert j S := by simp [hi, hij]
  have eB (k : ℕ) : e k (S.disjSum (insert i (insert j S))) = moment d x S
      (average J fun ξ => linear a ξ * (linear a ξ * (linear v ξ ^ k / k.factorial))) := by
    rw [← hlt _ S subset_rfl]
    simp only [e, hm, prod_insert hi', prod_insert hj, hci, hcj]
    congr 1
    funext ξ
    rw [← hs2]
    ring
  have hneg (b ξ : V → ℝ) : linear b (-ξ) = -linear b ξ := by simp [linear]
  have hZ : (average J fun ξ => linear v ξ ^ 0 / (Nat.factorial 0 : ℝ)) = partition J := by
    simp [partition]
  have hZt : Tame (rate J) (partition J) := tame_average hJ hJ0 (Tame.const (fun _ => le_rfl) 1)
  have hquad : Tame (fun _ => 0) fun ξ : V → ℝ => linear v ξ ^ 2 / 2 := by
    have h := tame_monomial (fun s : ι => c s) v ∅ 2
    have e : monomial (fun s : ι => c s) v ∅ 2 = fun ξ => linear v ξ ^ 2 / 2 := by
      funext ξ
      simp [monomial]
    rwa [e] at h
  have hsingle (y : V) : Tame (rate J) (single J a y) :=
    Tame.sum hκ _ fun k _ => (tame_pair hJ hJ0 y k).const_mul _
  have hpaired (y : V) : Tame (rate J) (paired J a v y) :=
    Tame.sum hκ _ fun p _ => (tame_four hJ hJ0 y _ _ _).const_mul _
  have t0 := trail_moment hJ0 hd hG hcj hZt hsingle (single_eq hJ a) S hS i
  have t2 := trail_moment hJ0 hd hG hcj (tame_average hJ hJ0 hquad) hpaired (paired_eq a v) S hS i
  rw [hci] at t0 t2
  have T0 : trail (fun s t => 2 * C s t) j (fun T => e 0 (T.disjSum T)) S i =
      2 * ∑ y, a y * moment d x S (single J a y) := by
    rw [← t0]
    exact trail_congr (fun T hT => by rw [eF 0 T hT, hZ]) i
  have T1 : trail (fun s t => 2 * C s t) j (fun T => e 1 (T.disjSum T)) S i = 0 := by
    rw [← trail_zero (fun s t => 2 * C s t) j S i]
    refine trail_congr (fun T hT => ?_) i
    rw [eF 1 T hT, show (average J fun ξ => linear v ξ ^ 1 / (Nat.factorial 1 : ℝ)) = fun _ => 0 from
      funext fun r => average_odd (fun ξ => by simp [hneg]) r, moment_zero]
  have T2 : trail (fun s t => 2 * C s t) j (fun T => e 2 (T.disjSum T)) S i =
      2 * ∑ y, a y * moment d x S (paired J a v y) := by
    rw [← t2]
    refine trail_congr (fun T hT => ?_) i
    rw [eF 2 T hT]
    simp
  have hins (k : ℕ) (s : ι ⊕ ι) (T : Finset (ι ⊕ ι)) (hs : s ∉ T) :=
    expect_insert hJ hJ0 hd hG c' v hs k
  have main := second_order hi hj hij hL' hLt hC hCs (b := fun s => gram G (c s) v)
    (by simp only [hci, hcj]) (e₀ := e 0) (e₁ := e 1) (e₂ := e 2)
    (fun s T hs => by
      have := hins 0 s T hs
      simpa using this)
    (fun s T hs => by
      have := hins 1 s T hs
      simpa using this)
    (fun s T hs => by
      have := hins 2 s T hs
      simpa using this)
    (by
      have h := eF 0 ∅ (empty_subset S)
      rw [hZ] at h
      have h1 : (∅ : Finset ι).disjSum (∅ : Finset ι) = ∅ := by simp
      rw [h1] at h
      rw [h]
      exact moment_pos hZt hd x ∅)
    (by
      rw [eF 0 S subset_rfl, hZ]
      exact moment_pos hZt hd x S)
    (by
      rw [eU 0, show (average J fun ξ => linear a ξ * (linear v ξ ^ 0 / (Nat.factorial 0 : ℝ))) =
        fun _ => 0 from funext fun r => average_odd (fun ξ => by simp [hneg]) r, moment_zero])
    (by
      rw [eA, eB, T0, ← two_mul]
      congr 1
      have h1 : (average J fun ξ => linear a ξ * (linear a ξ * (linear v ξ ^ 0 / (Nat.factorial 0 : ℝ)))) =
          fun r => ∑ y, a y * single J a y r := by
        funext r
        have := average_quadratic (J := J) a a r
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        rw [this]
        refine sum_congr rfl fun y _ => ?_
        rw [single, mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [h1, moment_sum hκ _ (fun y _ => (hsingle y).const_mul _) hd]
      simp only [moment_const_mul])
    (by
      have h1 : (average J fun ξ => linear a ξ * (linear a ξ * (linear v ξ ^ 1 / (Nat.factorial 1 : ℝ)))) =
          fun _ => 0 := funext fun r => average_odd (fun ξ => by simp [hneg]) r
      rw [eA, eB, T1, h1, moment_zero, add_zero])
  rw [eF 0 S subset_rfl, hZ, eA, eB, T2, eU 1] at main
  have hct : Tame (rate J) (crossing J a v) :=
    Tame.sum hκ _ fun i _ => Tame.sum hκ _ fun j _ => Tame.sum hκ _ fun k _ => Tame.sum hκ _
      fun l _ => (tame_four hJ hJ0 i k j l).const_mul _
  have hq : (average J fun ξ => linear a ξ * (linear a ξ * (linear v ξ ^ 2 / (Nat.factorial 2 : ℝ)))) =
      fun r => ∑ y, a y * paired J a v y r + crossing J a v r := by
    funext r
    have h1 : (fun ξ : V → ℝ => linear a ξ * (linear a ξ * (linear v ξ ^ 2 / (Nat.factorial 2 : ℝ)))) =
        fun ξ => 1 / 2 * (linear a ξ * (linear a ξ * linear v ξ ^ 2)) := by
      funext ξ
      simp only [Nat.factorial_two, Nat.cast_ofNat]
      ring
    rw [h1, average_const_mul, average_quartic hJ]
    ring
  have hU : (average J fun ξ => linear a ξ * (linear v ξ ^ 1 / (Nat.factorial 1 : ℝ))) =
      average J fun ξ => linear a ξ * linear v ξ := by simp
  rw [hU, hq, moment_add (Tame.sum hκ _ fun y _ => (hpaired y).const_mul _) hct hd,
    moment_sum hκ _ (fun y _ => (hpaired y).const_mul _) hd] at main
  simp only [moment_const_mul] at main
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
