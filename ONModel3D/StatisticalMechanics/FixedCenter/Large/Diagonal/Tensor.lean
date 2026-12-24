module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Single

/-! Tests at an independent set of sites. If two different tests never act on
the function together, the squares of all tests are bounded together by one
square, uniform-phase-diagram/arm/diagonal.md, (9) and lines 193–196. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [DecidableEq V] [Fintype V] {B : V → V → ℝ} {g : V}

theorem block_mem_pos (i : V) : block B g i ∈ posCone V :=
  mul_mem (rad_mem_pos i) (prod_mem fun p _ => move_mem_pos p.1 p.2)

omit [Fintype V] in
theorem act_mul (p q : Word V) (F : Field V) : act (p * q) F = act p (act q F) := by
  rw [show act (p * q) = act p * act q from map_mul act p q]
  rfl

omit [Fintype V] in
theorem freeze_mul (j : V) (u : ℝ) (e : V → ℤ) (F G : Field V) :
    freeze j u e (F * G) = freeze j u e F * freeze j u e G := rfl

omit [Fintype V] in
theorem freeze_sqr {i j : V} (h : i ≠ j) (u : ℝ) (e : V → ℤ) : freeze j u e (sqr i) = sqr i := by
  funext r
  ext R
  change update R j (R j * u) i ^ 2 = R i ^ 2
  rw [update_of_ne h]

/-- Independent sites with bounded edges. -/
structure Sparse (B : V → V → ℝ) (g : V) (A : Finset V) (d : ℕ) (K : ℝ) : Prop where
  degree : ∀ i ∈ A, (near B g i).card ≤ d
  upper : ∀ i ∈ A, ∀ y, B i y ≤ K
  independent : ∀ i ∈ A, ∀ j ∈ A, B i j = 0

theorem Sparse.not_near {A : Finset V} {d : ℕ} {K : ℝ} (h : Sparse B g A d K) {i j : V}
    (hi : i ∈ A) (hj : j ∈ A) : j ∉ near B g i := by
  intro h1
  exact (Finset.mem_filter.mp h1).2.2 (h.independent i hi j hj)

theorem Sparse.subset {A A' : Finset V} {d : ℕ} {K : ℝ} (h : Sparse B g A d K) (hA : A' ⊆ A) :
    Sparse B g A' d K where
  degree i hi := h.degree i (hA hi)
  upper i hi := h.upper i (hA hi)
  independent i hi j hj := h.independent i (hA hi) j (hA hj)

theorem slice_leftover (l : ℝ) (i : V) (D : Finset (V × V)) (f : Field V) (u : ℝ) :
    slice u (leftover B g l i D f) = u • (rest B g l i D f u * rest B g l i D f u) := by
  funext r
  ext R
  change u * (rest B g l i D f u r R) ^ 2 = u * (rest B g l i D f u r R * rest B g l i D f u r R)
  rw [sq]

/-- A test at another site does not see the part which was removed. -/
theorem probe_rest {A : Finset V} {d : ℕ} {K : ℝ} (hA : Sparse B g A d K) {i j : V} (hi : i ∈ A)
    (hj : j ∈ A) (h : i ≠ j) {f : Field V} (hf : probe B g i (probe B g j f) = 0) (l : ℝ)
    (D : Finset (V × V)) (u : ℝ) :
    probe B g i (rest B g l j D f u) = freeze j u (total D) (probe B g i f) := by
  rw [rest, map_sub, map_smul, probe_mul (freeOf_coef h.symm (hA.not_near hj hi) D u), hf, mul_zero,
    smul_zero, sub_zero, probe_freeze h (hA.not_near hi hj)]

/-- The squares of the tests at all sites of an independent set. -/
theorem tensor (hB : Coupling B) {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (A : Finset V)
    (hA : Sparse B g A d K) : ∀ f : Field V,
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → probe B g i (probe B g j f) = 0) → ∀ r, ∀ R ∈ box V,
        (cap d K)⁻¹ * ∑ i ∈ A, act (∏ j ∈ A.erase i, block B g j)
          (sqr i * (probe B g i f * probe B g i f)) r R ≤
            act (∏ j ∈ A, block B g j) (f * f) r R := by
  let l := (cap d K)⁻¹
  have hl : 0 < l := inv_pos.mpr (cap_pos hK)
  induction A using Finset.induction_on with
  | empty =>
    intro f _ r R _
    rw [Finset.sum_empty, mul_zero, Finset.prod_empty, map_one]
    exact mul_self_nonneg _
  | insert j A hj ih =>
    intro f hf r R hR
    have hsub : A ⊆ insert j A := Finset.subset_insert _ _
    have hjj : j ∈ insert j A := Finset.mem_insert_self _ _
    let Q := ∏ i ∈ A, block B g i
    let P := (ring B g j).powerset
    have hQ : Q ∈ posCone V := prod_mem fun i _ => block_mem_pos i
    have hne (i : V) (hi : i ∈ A) : i ≠ j := fun h => hj (h ▸ hi)
    let w := probe B g j f
    let X (i : V) : Field V := sqr i * (probe B g i f * probe B g i f)
    let Qi (i : V) := ∏ k ∈ A.erase i, block B g k
    -- the block at the new site
    have h1 : act (∏ i ∈ insert j A, block B g i) (f * f) r R =
        act Q (act (block B g j) (f * f)) r R := by
      rw [Finset.prod_insert hj, mul_comm, act_mul]
    have h2 (r : V → ℤ) (R : V → ℝ) (hR : R ∈ box V) :
        (l • (sqr j * (w * w)) + ∑ D ∈ P, sqr j * avg (leftover B g l j D f)) r R ≤
          act (block B g j) (f * f) r R := by
      have h3 := single_site hB (g := g) hK (hA.degree j hjj) (hA.upper j hjj) f r hR
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (R j))
      rw [act_block]
      change l * (R j ^ 2 * (w r R * w r R)) + (∑ D ∈ P, sqr j * avg (leftover B g l j D f)) r R ≤
        R j ^ 2 * (∑ D ∈ P, dilate j (total D) unit (f * f)) r R
      rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply,
        ContinuousMap.coe_sum, Finset.sum_apply]
      refine le_trans (le_of_eq ?_) h4
      rw [mul_add, Finset.mul_sum]
      congr 1
      change _ = R j ^ 2 * (l * w r R ^ 2)
      ring
    rw [h1]
    refine le_trans ?_ (act_mono hQ h2 r hR)
    rw [map_add, map_smul, map_sum]
    change _ ≤ l * act Q (sqr j * (w * w)) r R +
      (∑ D ∈ P, act Q (sqr j * avg (leftover B g l j D f))) r R
    rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_insert hj, mul_add,
      Finset.erase_insert hj]
    refine add_le_add le_rfl ?_
    have hsq : ∀ F : Field V, act Q (sqr j * F) = sqr j * act Q F := fun F =>
      act_blocks_mul A (fun i hi => freeOf_sqr (hne i hi).symm) (fun _ _ => rfl) F
    have hsqi (i : V) : ∀ F : Field V, act (Qi i) (sqr j * F) = sqr j * act (Qi i) F := fun F =>
      act_blocks_mul (A.erase i) (fun k hk => freeOf_sqr (hne k (Finset.mem_of_mem_erase hk)).symm)
        (fun _ _ => rfl) F
    -- the other sites
    have h5 (i : V) (hi : i ∈ A) : act (∏ k ∈ (insert j A).erase i, block B g k) (X i) r R =
        ∑ D ∈ P, R j ^ 2 * act (Qi i) (dilate j (total D) unit (X i)) r R := by
      rw [Finset.erase_insert_of_ne (hne i hi).symm,
        Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h)), mul_comm, act_mul,
        act_block, hsqi, map_sum]
      change R j ^ 2 * (∑ D ∈ P, act (Qi i) (dilate j (total D) unit (X i))) r R = _
      rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
    have h6 (D : Finset (V × V)) : l * ∑ i ∈ A, act (Qi i) (dilate j (total D) unit (X i)) r R ≤
        act Q (avg (leftover B g l j D f)) r R := by
      choose H hH1 hH2 using fun i => Averages.act (Qi i) (sweep j (total D) unit (X i))
      obtain ⟨H', h1', h2'⟩ := Averages.act Q (leftover B g l j D f)
      have h7 : l * ∑ i ∈ A, act (Qi i) (dilate j (total D) unit (X i)) r R =
          avg (l • ∑ i ∈ A, H i) r R := by
        have h8 : avg (∑ i ∈ A, H i) = ∑ i ∈ A, avg (H i) := by
          let T : Path V →+ Field V := ⟨⟨avg, by
            have := avg_smul (0 : ℝ) (0 : Path V)
            rwa [zero_smul, zero_smul] at this⟩, avg_add⟩
          exact map_sum T H A
        rw [avg_smul, h8]
        change _ = l * (∑ i ∈ A, avg (H i)) r R
        rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [hH2 i]
          rfl
      rw [h7, ← h2']
      refine avg_mono fun u hu => ?_
      have h9 : slice u (l • ∑ i ∈ A, H i) r R = l * ∑ i ∈ A, slice u (H i) r R := by
        change l * (∑ i ∈ A, H i) r (u, R) = _
        rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
        rfl
      rw [h9, h1', slice_leftover, map_smul]
      have h10 := ih (hA.subset hsub) (rest B g l j D f u) (fun i hi k hk hik => by
        have hi' := hsub hi
        have hk' := hsub hk
        rw [probe_rest hA hk' hjj (hne k hk) (hf k hk' j hjj (hne k hk)),
          probe_freeze (hne i hi) (hA.not_near hi' hjj), hf i hi' k hk' hik, map_zero]) r R hR
      have h11 (i : V) (hi : i ∈ A) : slice u (H i) r R = u * act (Qi i)
          (sqr i * (probe B g i (rest B g l j D f u) * probe B g i (rest B g l j D f u))) r R := by
        have hi' := hsub hi
        rw [hH1 i, slice_sweep, map_smul,
          probe_rest hA hi' hjj (hne i hi) (hf i hi' j hjj (hne i hi))]
        change u * act (Qi i) (freeze j u (total D) (X i)) r R = _
        rw [freeze_mul, freeze_mul, freeze_sqr (hne i hi)]
      rw [Finset.sum_congr rfl h11, ← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h10 hu.1
    calc l * ∑ i ∈ A, act (∏ k ∈ (insert j A).erase i, block B g k) (X i) r R
        = ∑ D ∈ P, R j ^ 2 * (l * ∑ i ∈ A, act (Qi i) (dilate j (total D) unit (X i)) r R) := by
          rw [Finset.sum_congr rfl h5, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ D ∈ P, R j ^ 2 * act Q (avg (leftover B g l j D f)) r R :=
          Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (h6 D) (sq_nonneg _)
      _ = ∑ D ∈ P, act Q (sqr j * avg (leftover B g l j D f)) r R := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [hsq]
          rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
