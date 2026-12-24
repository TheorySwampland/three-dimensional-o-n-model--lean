module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Count

/-! Sums over all closed walks shorter than a given length, sorted by the numbers
of steps. The walks which visit a site are compared with their extensions by
excursions to all neighbours, uniform-phase-diagram/arm/diagonal.md, (4) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- The weight of all closed walks shorter than `N` with given numbers of steps. -/
def weight (B : V → V → ℝ) (g : V) (N : ℕ) (t : V × V →₀ ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (walk B g n g).coeff t

theorem weight_nonneg (hB : Coupling B) (N : ℕ) (t : V × V →₀ ℕ) : 0 ≤ weight B g N t :=
  Finset.sum_nonneg fun n _ => coeff_walk_nonneg hB n g t

/-- The numbers of steps which occur. -/
def shapes (B : V → V → ℝ) (g : V) (N : ℕ) : Finset (V × V →₀ ℕ) :=
  (∑ n ∈ Finset.range N, walk B g n g).support

theorem weight_eq (N : ℕ) (t : V × V →₀ ℕ) :
    weight B g N t = (∑ n ∈ Finset.range N, walk B g n g).coeff t := (coeff_sum _ _ _).symm

theorem weight_eq_zero {N : ℕ} {t : V × V →₀ ℕ} (h : t ∉ shapes B g N) : weight B g N t = 0 := by
  rw [weight_eq]
  exact notMem_support_iff.mp h

theorem partialSum_eq (F : Field V) (N : ℕ) (r : V → ℤ) (R : V → ℝ) :
    partialSum B g F N g r R =
      ∑ t ∈ shapes B g N, weight B g N t * act (powers (leave t) t) F r R := by
  have h1 : partialSum B g F N g = act (word (∑ n ∈ Finset.range N, walk B g n g)) F := by
    rw [partialSum, map_sum, map_sum, LinearMap.sum_apply]
  have h2 (t : V × V →₀ ℕ) (c : ℝ) : word (monomial t c) = c • powers (leave t) t := by
    rw [← word_monomial, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, (∑ n ∈ Finset.range N, walk B g n g).as_sum, map_sum, map_sum, LinearMap.sum_apply]
  change (∑ t ∈ shapes B g N, act (word (monomial t _)) F) r R = _
  rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h2, map_smul, ← weight_eq]
  rfl

theorem weight_trips (hB : Coupling B) {i : V} (hi : i ≠ g) {d : ℕ} (hd : (near B g i).card ≤ d)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : ∀ y ∈ near B g i, κ ≤ B i y) (N : ℕ)
    (t : V × V →₀ ℕ) (ht : 1 ≤ leave t i) :
    κ ^ (2 * d) * weight B g N t ≤ weight B g (N + 2 * d) (trips i (near B g i) + t) := by
  let Y := near B g i
  let f (n : ℕ) : ℝ := (walk B g n g).coeff (trips i Y + t)
  have hf (n : ℕ) : 0 ≤ f n := coeff_walk_nonneg hB n g _
  have h1 : κ ^ (2 * d) ≤ ∏ y ∈ Y, B i y * B y i := by
    have h2 : (κ * κ) ^ Y.card ≤ ∏ y ∈ Y, B i y * B y i := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hκ0 hκ0) fun y hy => ?_
      rw [hB.symm y i]
      exact mul_le_mul (hκ y hy) (hκ y hy) hκ0 (hB.nonneg _ _)
    refine le_trans ?_ h2
    rw [← sq, ← pow_mul]
    exact pow_le_pow_of_le_one hκ0 hκ1 (Nat.mul_le_mul_left 2 hd)
  calc κ ^ (2 * d) * weight B g N t ≤ (∏ y ∈ Y, B i y * B y i) * weight B g N t :=
        mul_le_mul_of_nonneg_right h1 (weight_nonneg hB _ _)
    _ ≤ ∑ n ∈ Finset.range N, f (n + 2 * Y.card) := by
        rw [weight, Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ => coeff_walk_trips hB hi Y n g t ht
    _ = ∑ k ∈ (Finset.range N).image (· + 2 * Y.card), f k :=
        (Finset.sum_image fun a _ b _ h => Nat.add_right_cancel h).symm
    _ ≤ ∑ k ∈ Finset.range (N + 2 * d), f k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_range] at hn ⊢
        have : 2 * Y.card ≤ 2 * d := Nat.mul_le_mul_left 2 hd
        omega

/-- The function which vanishes if the walk does not visit `i`. -/
def visit (B : V → V → ℝ) (g i : V) : Field V :=
  target B g i - (16 : ℝ) • (sqr i * target B g i)

theorem visit_apply (i : V) (r : V → ℤ) (R : V → ℝ) :
    visit B g i r R = (1 - 16 * R i ^ 2) * target B g i r R := by
  change target B g i r R - 16 * (R i ^ 2 * target B g i r R) = _
  ring

theorem isPos_target (i : V) : IsPos (target B g i) := fun _ _ _ => sq_nonneg _

theorem visit_le (i : V) (r : V → ℤ) (R : V → ℝ) : visit B g i r R ≤ target B g i r R := by
  rw [visit_apply]
  have h1 : 0 ≤ target B g i r R := sq_nonneg _
  have h2 := mul_nonneg (sq_nonneg (R i)) h1
  linarith only [h2]

/-- Without a visit at `i` the radius at `i` keeps its value. -/
theorem visit_zero (i : V) {t : V × V → ℕ} (ht : leave t i = 0) (r : V → ℤ) {R : V → ℝ}
    (hR : R i = 1 / 4) : act (powers (leave t) t) (visit B g i) r R = 0 := by
  have h1 : act (powers (leave t) t) (sqr i * target B g i) =
      sqr i * act (powers (leave t) t) (target B g i) := by
    let M : Submonoid (Word V) :=
      { carrier := {p | ∀ F, act p (sqr i * F) = sqr i * act p F}
        mul_mem' := fun {p q} hp hq F => by rw [act_mul, hq, hp, act_mul]
        one_mem' := fun F => by
          rw [map_one]
          rfl }
    have h2 : outer i t ∈ M :=
      M.mul_mem (M.prod_mem fun x hx => M.pow_mem
          (fun F => act_rad_mul (freeOf_sqr (Finset.ne_of_mem_erase hx).symm) F) _)
        (M.prod_mem fun p _ => M.pow_mem (fun F => act_move_mul (fun _ _ => rfl) p.1 p.2 F) _)
    rw [powers_outer, ht, pow_zero, one_mul]
    exact h2 _
  rw [visit, map_sub, map_smul, h1]
  change act (powers (leave t) t) (target B g i) r R -
    16 * (R i ^ 2 * act (powers (leave t) t) (target B g i) r R) = 0
  rw [hR]
  ring

/-- Sums over visits at one site, before and after the excursions are inserted. -/
theorem sum_visit_le (hB : Coupling B) {i : V} (hi : i ≠ g) {d : ℕ} (hd : (near B g i).card ≤ d)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : ∀ y ∈ near B g i, κ ≤ B i y) (N : ℕ) (r : V → ℤ) :
    κ ^ (2 * d) * share d * partialSum B g (visit B g i) N g r (low B g i) ≤
      ∑ t ∈ (shapes B g (N + 2 * d)).filter
          (fun t : V × V →₀ ℕ => 1 ≤ leave t i ∧ ∀ p ∈ ring B g i, 1 ≤ t p),
        weight B g (N + 2 * d) t * act (remain B g t {i}) (goal B g i) r 1 := by
  let e := trips i (near B g i)
  let q (t : V × V →₀ ℕ) : Prop := 1 ≤ leave t i ∧ ∀ p ∈ ring B g i, 1 ≤ t p
  let G (t : V × V →₀ ℕ) : ℝ := if q t then
    weight B g (N + 2 * d) t * act (remain B g t {i}) (goal B g i) r 1 else 0
  have h1b : (1 : V → ℝ) ∈ box V := fun _ => ⟨zero_le_one, le_rfl⟩
  have hgoal : IsPos (goal B g i) := fun _ R hR =>
    mul_nonneg (pow_nonneg (hR i).1 4) (sq_nonneg _)
  have hG (t) : 0 ≤ G t := by
    simp only [G]
    split_ifs
    · exact mul_nonneg (weight_nonneg hB _ _) (powers_mem_pos _ _ _ hgoal r 1 h1b)
    · exact le_rfl
  have hlow : low B g i ∈ box V := fun x => by
    rw [low]
    by_cases hx : x ∈ near B g i
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
      exact ⟨by norm_num, by norm_num⟩
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact update_box h1b i ⟨by norm_num, by norm_num⟩ x
  have hli : low B g i i = 1 / 4 := by
    rw [low, Finset.piecewise_eq_of_notMem _ _ _ (self_not_near hB i), Function.update_self]
  have h1 (t : V × V →₀ ℕ) (ht : 1 ≤ leave t i) : κ ^ (2 * d) * share d *
      (weight B g N t * act (powers (leave t) t) (visit B g i) r (low B g i)) ≤ G (e + t) := by
    have he : ⇑(e + t) = ⇑t + mark (ring B g i) := by
      rw [Finsupp.coe_add, trips_near hB, add_comm]
    have hq : q (e + t) := by
      constructor
      · refine ht.trans (Finset.sum_le_sum fun w _ => ?_)
        rw [Finsupp.add_apply]
        exact Nat.le_add_left _ _
      · intro p hp
        rw [he, Pi.add_apply, mark, ite_eq_left hp]
        exact Nat.le_add_left _ _
    have h2 : act (powers (leave t) t) (visit B g i) r (low B g i) ≤
        act (powers (leave t) t) (target B g i) r (low B g i) :=
      act_mono (powers_mem_pos _ _) (fun r R _ => visit_le i r R) r hlow
    have h3 := compare (g := g) hB hd t r
    have h4 := weight_trips hB hi hd hκ0 hκ1 hκ N t ht
    have h5 : 0 ≤ act (powers (leave t) t) (target B g i) r (low B g i) :=
      powers_mem_pos _ _ _ (isPos_target i) r _ hlow
    have hw := weight_nonneg (g := g) hB N t
    have hk : 0 ≤ κ ^ (2 * d) := pow_nonneg hκ0 _
    simp only [G]
    rw [ite_eq_left hq, he]
    calc _ ≤ κ ^ (2 * d) * share d *
          (weight B g N t * act (powers (leave t) t) (target B g i) r (low B g i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hw)
            (mul_nonneg hk (share_pos d).le)
      _ = (κ ^ (2 * d) * weight B g N t) *
          (share d * act (powers (leave t) t) (target B g i) r (low B g i)) := by ring
      _ ≤ _ := mul_le_mul h4 h3 (mul_nonneg (share_pos d).le h5) (weight_nonneg hB _ _)
  let s := (shapes B g N).filter fun t : V × V →₀ ℕ => 1 ≤ leave t i
  have h2 : κ ^ (2 * d) * share d * partialSum B g (visit B g i) N g r (low B g i) ≤
      ∑ t ∈ s, G (e + t) := by
    rw [partialSum_eq, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with ht
    · exact h1 t ht
    · rw [visit_zero i (by omega) r hli, mul_zero, mul_zero]
  refine h2.trans (le_trans ?_ (le_of_eq (Finset.sum_filter _ _).symm))
  change _ ≤ ∑ t ∈ shapes B g (N + 2 * d), G t
  rw [← Finset.sum_image (f := G) (g := fun t : V × V →₀ ℕ => e + t) (s := s)
    fun a _ b _ h => add_left_cancel h]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left
    (s₂ := shapes B g (N + 2 * d))) fun t _ _ => hG t).trans_eq ?_
  refine (Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_).symm
  simp only [G]
  rw [weight_eq_zero ht, zero_mul, ite_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
