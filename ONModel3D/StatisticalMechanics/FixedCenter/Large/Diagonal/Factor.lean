module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Linear
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Walk
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A word is the product of the blocks at the sites of an independent set and a
remaining word. The square of a sum of charges is bounded below site by site,
uniform-phase-diagram/arm/diagonal.md, lines 98–126 and 193–196. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- A product of powers of the operators. -/
def powers (n : V → ℕ) (k : V × V → ℕ) : Word V :=
  (∏ x, rad x ^ n x) * ∏ p, move p.1 p.2 ^ k p

theorem powers_mem_pos (n : V → ℕ) (k : V × V → ℕ) : powers n k ∈ posCone V :=
  mul_mem (prod_mem fun x _ => pow_mem (rad_mem_pos x) _)
    (prod_mem fun p _ => pow_mem (move_mem_pos p.1 p.2) _)

/-- The number of steps which leave a site. -/
def leave (t : V × V → ℕ) (x : V) : ℕ := ∑ y, t (x, y)

omit [DecidableEq V] in
theorem word_monomial (t : V × V →₀ ℕ) :
    word (MvPolynomial.monomial t 1) = powers (leave t) t := by
  rw [word, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _
    fun _ => pow_zero _, powers]
  simp only [letter, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  change ∏ y, rad x ^ t (x, y) = rad x ^ ∑ y, t (x, y)
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- One at the elements of a set. -/
def mark {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) : ℕ := if i ∈ S then 1 else 0

theorem powers_split {n : V → ℕ} {k : V × V → ℕ} (Q : Finset V) (P : Finset (V × V))
    (hQ : ∀ x ∈ Q, 1 ≤ n x) (hP : ∀ p ∈ P, 1 ≤ k p) :
    powers n k = powers (n - mark Q) (k - mark P) * ((∏ x ∈ Q, rad x) * ∏ p ∈ P, move p.1 p.2) := by
  have h1 : (∏ x, rad x ^ n x : Word V) = (∏ x, rad x ^ (n - mark Q) x) * ∏ x ∈ Q, rad x := by
    have h2 : (∏ x ∈ Q, rad x : Word V) = ∏ x, rad x ^ mark Q x := by
      simp only [mark, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add]
    congr 1
    by_cases h : x ∈ Q
    · have := hQ x h
      simp only [Pi.sub_apply, mark, h, ite_true]
      omega
    · simp [mark, h]
  have h3 : (∏ p, move p.1 p.2 ^ k p : Word V) =
      (∏ p, move p.1 p.2 ^ (k - mark P) p) * ∏ p ∈ P, move p.1 p.2 := by
    have h2 : (∏ p ∈ P, move p.1 p.2 : Word V) = ∏ p, move p.1 p.2 ^ mark P p := by
      simp only [mark, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    by_cases h : p ∈ P
    · have := hP p h
      simp only [Pi.sub_apply, mark, h, ite_true]
      omega
    · simp [mark, h]
  rw [powers, powers, h1, h3]
  ring

/-- All directed edges at the sites of a set. -/
def rings (B : V → V → ℝ) (g : V) (A : Finset V) : Finset (V × V) := A.biUnion (ring B g)

theorem mem_ring {i : V} {p : V × V} : p ∈ ring B g i ↔
    (p.1 = i ∧ p.2 ∈ near B g i) ∨ (p.2 = i ∧ p.1 ∈ near B g i) := by
  rw [ring, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr ⟨rfl, hy⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
    · exact Or.inr ⟨p.1, h2, by rw [← h1]⟩

variable {A : Finset V} {d : ℕ} {K : ℝ}

theorem Sparse.disjoint (hA : Sparse B g A d K) {i j : V} (hi : i ∈ A) (hj : j ∈ A) (h : i ≠ j) :
    Disjoint (ring B g i) (ring B g j) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  rw [mem_ring] at h1 h2
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact h (a1.symm.trans b1)
  · exact hA.not_near hi hj (b1 ▸ a2)
  · exact hA.not_near hi hj (b1 ▸ a2)
  · exact h (a1.symm.trans b1)

theorem prod_block (hA : Sparse B g A d K) :
    ∏ i ∈ A, block B g i = (∏ i ∈ A, rad i) * ∏ p ∈ rings B g A, move p.1 p.2 := by
  simp only [block, Finset.prod_mul_distrib]
  rw [rings, Finset.prod_biUnion fun i hi j hj h => hA.disjoint hi hj h]

/-- The remaining word after the blocks at the sites of `A` are removed. -/
def remain (B : V → V → ℝ) (g : V) (t : V × V → ℕ) (A : Finset V) : Word V :=
  powers (leave t - mark A) (t - mark (rings B g A))

theorem powers_blocks (hA : Sparse B g A d K) {t : V × V → ℕ} (h1 : ∀ i ∈ A, 1 ≤ leave t i)
    (h2 : ∀ i ∈ A, ∀ p ∈ ring B g i, 1 ≤ t p) :
    powers (leave t) t = remain B g t A * ∏ i ∈ A, block B g i := by
  rw [prod_block hA, remain]
  refine powers_split A (rings B g A) h1 fun p hp => ?_
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hp
  exact h2 i hi p h

theorem remain_blocks (hA : Sparse B g A d K) {t : V × V → ℕ} (h1 : ∀ i ∈ A, 1 ≤ leave t i)
    (h2 : ∀ i ∈ A, ∀ p ∈ ring B g i, 1 ≤ t p) {i : V} (hi : i ∈ A) :
    remain B g t A * ∏ j ∈ A.erase i, block B g j = remain B g t {i} := by
  have hs : A.erase i ⊆ A := Finset.erase_subset _ _
  have hr : rings B g {i} = ring B g i := Finset.singleton_biUnion
  have hd {j : V} (hj : j ∈ A.erase i) : Disjoint (ring B g i) (ring B g j) :=
    hA.disjoint hi (hs hj) (Finset.ne_of_mem_erase hj).symm
  rw [prod_block (hA.subset hs)]
  have h3 : leave t - mark A = (leave t - mark {i}) - mark (A.erase i) := by
    funext x
    simp only [Pi.sub_apply, mark, Finset.mem_singleton, Finset.mem_erase]
    by_cases hx : x = i
    · subst hx
      simp [hi]
    · simp [hx]
  have h4 : t - mark (rings B g A) = (t - mark (rings B g {i})) - mark (rings B g (A.erase i)) := by
    funext p
    have h5 : p ∈ rings B g A ↔ p ∈ ring B g i ∨ p ∈ rings B g (A.erase i) := by
      rw [rings, rings, ← Finset.insert_erase hi, Finset.biUnion_insert, Finset.mem_union,
        Finset.erase_insert (Finset.notMem_erase i A)]
    simp only [Pi.sub_apply, mark, hr, h5]
    by_cases h6 : p ∈ ring B g i
    · have h7 : p ∉ rings B g (A.erase i) := fun h => by
        obtain ⟨j, hj, h8⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hd hj) h6 h8
      simp [h6, h7]
    · simp [h6]
  rw [remain, remain, h3, h4]
  refine (powers_split (A.erase i) (rings B g (A.erase i)) (fun x hx => ?_) fun p hp => ?_).symm
  · have := h1 x (hs hx)
    simp only [Pi.sub_apply, mark, Finset.mem_singleton, ite_eq_right (Finset.ne_of_mem_erase hx)]
    omega
  · obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hp
    have h6 : p ∉ ring B g i := fun h' => Finset.disjoint_left.mp (hd hj) h' h
    have := h2 j (hs hj) p h
    simp only [Pi.sub_apply, mark, hr, ite_eq_right h6]
    omega

/-- The square of a charge at half of the radius, with four powers of the radius. -/
def goal (B : V → V → ℝ) (g i : V) : Field V := fun r =>
  ⟨fun R => R i ^ 4 * vacant B g (r + hop i g) (update R i (R i * (1 / 2))) ^ 2,
    ((continuous_apply i).pow 4).mul (((vacant B g (r + hop i g)).continuous.comp
      (continuous_id.update i ((continuous_apply i).mul continuous_const))).pow 2)⟩

theorem reach_ge (hB : Coupling B) (i : V) (r : V → ℤ) {R : V → ℝ} (hR : R ∈ box V) :
    1 / 60 * (R i * vacant B g (r + hop i g) (update R i (R i * (1 / 2)))) ≤ reach B g i r R := by
  let q (u : ℝ) : ℝ := vacant B g (r + hop i g) (update R i (R i * u))
  have hq : Continuous q := (vacant B g _).continuous.comp
    (continuous_const.update i (continuous_const.mul continuous_id))
  have hm (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : R i * u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hR i).1 hu.1, (mul_le_mul (hR i).2 hu.2 hu.1 zero_le_one).trans_eq (one_mul 1)⟩
  have h0 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ q u :=
    isPos_vacant hB _ _ (update_box hR i (hm u hu))
  have hc : Continuous fun u => bump u * q u := bump.continuous.mul hq
  have h1 : ∫ u in (1 / 2 : ℝ)..1, bump u * q (1 / 2) = 1 / 60 * q (1 / 2) := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hd (u : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5) (bump u) u := by
      refine ((((hasDerivAt_pow 3 u).div_const 3).sub ((hasDerivAt_pow 4 u).div_const 2)).add
        ((hasDerivAt_pow 5 u).div_const 5)).congr_deriv ?_
      rw [bump_apply]
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (bump.continuous.intervalIntegrable _ _)]
    norm_num
  have hb (u : ℝ) : 0 ≤ bump u := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : ∫ u in (1 / 2 : ℝ)..1, bump u * q (1 / 2) ≤ ∫ u in (1 / 2 : ℝ)..1, bump u * q u := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((bump.continuous.mul continuous_const).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun u hu => mul_le_mul_of_nonneg_left ?_ (hb u)
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.1.trans hu.1, hu.2⟩
    exact isMono_vacant hB _ _ (update_box hR i (hm _ hh)) _ (update_box hR i (hm u hu'))
      (update_le_update_iff.mpr ⟨mul_le_mul_of_nonneg_left hu.1 (hR i).1, fun _ _ => le_rfl⟩)
  have h3 : ∫ u in (1 / 2 : ℝ)..1, bump u * q u ≤ ∫ u in (0 : ℝ)..1, bump u * q u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) 1)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hh.1 fun u hu =>
      mul_nonneg (hb u) (h0 u ⟨hu.1, hu.2.trans hh.2⟩))
  have h4 := mul_le_mul_of_nonneg_left ((h1.symm.trans_le h2).trans h3) (hR i).1
  refine le_trans (le_of_eq ?_) h4
  exact mul_left_comm _ _ _

/-- The lower bound for one word. -/
theorem word_ge (hB : Coupling B) (hK : 0 ≤ K) (hA : Sparse B g A d K) (hg : g ∉ A) (w : V → ℝ)
    {t : V × V → ℕ} (h1 : ∀ i ∈ A, 1 ≤ leave t i) (h2 : ∀ i ∈ A, ∀ p ∈ ring B g i, 1 ≤ t p)
    (r : V → ℤ) {R : V → ℝ} (hR : R ∈ box V) :
    (cap d K)⁻¹ / 3600 * ∑ i ∈ A, w i ^ 2 * act (remain B g t {i}) (goal B g i) r R ≤
      act (powers (leave t) t) (charges B g w * charges B g w) r R := by
  have hne (i : V) (hi : i ∈ A) : i ≠ g := fun h => hg (h ▸ hi)
  let β := charges B g w
  have hf : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → probe B g i (probe B g j β) = 0 := fun i hi j hj h => by
    rw [probe_charges hB (hne j hj), map_smul, probe_reach hB (hne i hi) h (hA.not_near hi hj),
      smul_zero]
  have hl : 0 < (cap d K)⁻¹ := inv_pos.mpr (cap_pos hK)
  have hp : remain B g t A ∈ posCone V := powers_mem_pos _ _
  have h3 := act_mono hp (F := (cap d K)⁻¹ • ∑ i ∈ A, act (∏ j ∈ A.erase i, block B g j)
    (sqr i * (probe B g i β * probe B g i β))) (G := act (∏ j ∈ A, block B g j) (β * β))
    (fun r R hR => by
      have h := tensor hB hK A hA β hf r R hR
      change (cap d K)⁻¹ * (∑ i ∈ A, act (∏ j ∈ A.erase i, block B g j)
        (sqr i * (probe B g i β * probe B g i β))) r R ≤ _
      rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
      exact h) r hR
  rw [← act_mul, ← powers_blocks hA h1 h2, map_smul, map_sum] at h3
  refine le_trans ?_ h3
  change _ ≤ (cap d K)⁻¹ * (∑ i ∈ A, act (remain B g t A) (act (∏ j ∈ A.erase i, block B g j)
    (sqr i * (probe B g i β * probe B g i β)))) r R
  rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply, div_mul_eq_mul_div, mul_div_assoc,
    Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hl.le
  rw [← act_mul, remain_blocks hA h1 h2 hi]
  have hp' : remain B g t {i} ∈ posCone V := powers_mem_pos _ _
  have h4 := act_mono hp' (F := (w i ^ 2 / 3600) • goal B g i)
    (G := sqr i * (probe B g i β * probe B g i β)) (fun r R hR => by
      rw [probe_charges hB (hne i hi)]
      change w i ^ 2 / 3600 * (R i ^ 4 * vacant B g (r + hop i g) (update R i (R i * (1 / 2))) ^ 2) ≤
        R i ^ 2 * (w i * reach B g i r R * (w i * reach B g i r R))
      have h5 := reach_ge (g := g) hB i r hR
      have h6 : 0 ≤ 1 / 60 * (R i * vacant B g (r + hop i g) (update R i (R i * (1 / 2)))) :=
        mul_nonneg (by norm_num) (mul_nonneg (hR i).1 (isPos_vacant hB _ _ (update_box hR i
          ⟨mul_nonneg (hR i).1 (by norm_num), by linarith only [(hR i).2, (hR i).1]⟩)))
      have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6 h5 2)
        (mul_nonneg (sq_nonneg (R i)) (sq_nonneg (w i)))
      refine le_trans (le_of_eq ?_) (h7.trans_eq ?_) <;> ring) r hR
  refine le_trans (le_of_eq ?_) h4
  rw [map_smul]
  change _ = w i ^ 2 / 3600 * act (remain B g t {i}) (goal B g i) r R
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
