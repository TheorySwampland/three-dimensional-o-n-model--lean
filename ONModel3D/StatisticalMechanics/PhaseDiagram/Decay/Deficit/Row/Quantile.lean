module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Interval

/-! The dyadic division of the ends of the columns by the quantiles of one vector,
slow/far.md, the time division given by the column vector itself. Columns which end at the
same time are never separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {A C R I : Type} [Fintype A] [Fintype C] [Fintype R] [Fintype I]


/-- The mass of the columns which end up to the time `t`. -/
def massTo (v : C → ℝ) (e : C → ℕ) (t : ℕ) : ℝ := ∑ c with e c ≤ t, v c ^ 2

/-- The dyadic position of a time in the mass of `v`. -/
def label (v : C → ℝ) (e : C → ℕ) (D t : ℕ) : ℕ := ⌊2^D * massTo v e t⌋₊

/-- The right half of the interval `i` at the level `s`. -/
def piece (v : C → ℝ) (e : C → ℕ) (D s i : ℕ) (c : C) : ℝ :=
  if label v e D (e c)/2^s = i+1 then v c else 0

open scoped Classical in
/-- The columns in the finest interval `i` which end after some time in this interval. -/
def rest (v : C → ℝ) (e : C → ℕ) (D i : ℕ) (c : C) : ℝ :=
  if label v e D (e c) = i ∧ ∃ j < e c, label v e D j = i then v c else 0

variable {v : C → ℝ} {e : C → ℕ} {D : ℕ}

theorem massTo_mono : Monotone (massTo v e) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h' => h'.trans h)
    fun _ _ _ => sq_nonneg _

theorem label_mono : Monotone (label v e D) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left (massTo_mono h) (by positivity))

theorem label_lt (hv : ∑ c, v c ^ 2 ≤ 1) (t : ℕ) : label v e D t < 2^(D+1) := by
  have h1 : massTo v e t ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hv
  have h2 : label v e D t ≤ 2^D := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity) h1
  exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) D.lt_succ_self)

omit [Fintype R] in
/-- The division of a vector by a time `j`, for a matrix without the columns ended by `j`. -/
theorem mulVec_split (hv : ∑ c, v c ^ 2 ≤ 1) {B : Matrix R C ℝ} {j : ℕ}
    (hB : ∀ r c, e c ≤ j → B r c = 0) :
    B *ᵥ v = (∑ s ∈ range (D+1), if label v e D j/2^s % 2 = 0 then
      B *ᵥ piece v e D s (label v e D j/2^s) else 0) + B *ᵥ rest v e D (label v e D j) := by
  classical
  ext r
  have h1 (s : ℕ) : (if label v e D j/2^s % 2 = 0 then
      B *ᵥ piece v e D s (label v e D j/2^s) else 0) r =
      ∑ c, if label v e D j/2^s % 2 = 0 ∧ label v e D (e c)/2^s = label v e D j/2^s + 1 then
        B r c * v c else 0 := by
    split_ifs with h
    · simp [h, mulVec, dotProduct, piece]
    · simp [h]
  rw [Pi.add_apply, Finset.sum_apply, sum_congr rfl fun s _ => h1 s, sum_comm, mulVec, mulVec, dotProduct,
    dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : e c ≤ j
  · simp [hB r c hc]
  · rw [not_le] at hc
    have h2 := congrArg (· * (B r c * v c))
      (indicator_lt (D+1) (label_lt (e := e) (D := D) hv j) (label_lt (e := e) (D := D) hv (e c)))
    simp only [ite_mul, one_mul, zero_mul, sum_mul] at h2
    rw [← h2, rest]
    obtain h | h := (label_mono (v := v) (e := e) (D := D) hc.le).eq_or_lt
    · rw [ite_eq_right h.not_lt, ite_eq_left ⟨h.symm,j,hc,rfl⟩, zero_add]
    · rw [ite_eq_left h, ite_eq_right fun h' => h.ne' h'.1, mul_zero, add_zero]

theorem rest_le (i : ℕ) : ∑ c, rest v e D i c ^ 2 ≤ (2^D)⁻¹ := by
  classical
  let Y : Finset C := {c | label v e D (e c) = i ∧ ∃ j < e c, label v e D j = i}
  have h1 : ∑ c, rest v e D i c ^ 2 = ∑ c ∈ Y, v c ^ 2 := by
    rw [sum_filter]
    exact sum_congr rfl fun c _ => by rw [rest]; split_ifs <;> simp
  rw [h1]
  obtain hY | hY := Y.eq_empty_or_nonempty
  · rw [hY, sum_empty]; positivity
  obtain ⟨a,ha,ha'⟩ := exists_min_image Y e hY
  obtain ⟨b,hb,hb'⟩ := exists_max_image Y e hY
  obtain ⟨-,j,hj,hj'⟩ := (mem_filter.mp ha).2
  have h2 : ∑ c ∈ Y, v c ^ 2 + massTo v e j ≤ massTo v e (e b) := by
    rw [massTo, massTo, ← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => sq_nonneg _
      obtain hc | hc := mem_union.mp hc
      · exact mem_filter.mpr ⟨mem_univ _, hb' c hc⟩
      · exact mem_filter.mpr ⟨mem_univ _,
          ((mem_filter.mp hc).2.trans hj.le).trans (hb' a ha)⟩
    · refine disjoint_left.mpr fun c hc hc' => ?_
      exact ((mem_filter.mp hc').2.trans_lt hj).not_ge (ha' c hc)
  have h3 : ⌊2^D * massTo v e (e b)⌋₊ = ⌊2^D * massTo v e j⌋₊ :=
    ((mem_filter.mp hb).2.1).trans hj'.symm
  have h4 := Nat.lt_floor_add_one (2^D * massTo v e (e b))
  have h5 := Nat.floor_le (a := 2^D * massTo v e j)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [h3] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2^D by positivity)]

/-- The pairing of two square sums. -/
theorem total_mul_le (N : Matrix I C ℝ) (Y : Matrix C A ℝ) :
    total (N * Y) ≤ √(total (Nᵀ * N)) * √(total (Y * Yᵀ)) := by
  have h1 : total (N * Y) = ∑ p : C × C, (Nᵀ * N) p.1 p.2 * (Y * Yᵀ) p.1 p.2 := by
    have h2 : total (N * Y) = trace ((N * Y)ᵀ * (N * Y)) := by
      rw [← total_transpose, total, trace]
      refine sum_congr rfl fun a _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => by rw [transpose_apply, sq]
    have h3 : Nᵀ * (N * Y) * Yᵀ = (Nᵀ * N) * (Y * Yᵀ) := by simp only [Matrix.mul_assoc]
    rw [h2, transpose_mul, Matrix.mul_assoc, trace_mul_comm, h3, trace, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun c' _ => ?_
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by rw [transpose_apply, transpose_apply, mul_comm]
  rw [h1, total_eq_sum, total_eq_sum, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The energy of the uncovered parts. -/
theorem rest_energy (hv : ∑ c, v c ^ 2 ≤ 1) (N : Matrix I C ℝ) {n : ℕ} (l : I → ℕ)
    (hl : ∀ i, l i < n) :
    ∑ i, (N *ᵥ rest v e D (l i)) i ^ 2 ≤ √(total (Nᵀ * N)) * √((2^D)⁻¹) := by
  classical
  let Y : Matrix C (Fin n) ℝ := Matrix.of fun c i => rest v e D i c
  have h1 : ∑ i, (N *ᵥ rest v e D (l i)) i ^ 2 ≤ total (N * Y) := by
    refine sum_le_sum fun i _ => ?_
    have h2 : (N *ᵥ rest v e D (l i)) i = (N * Y) i ⟨l i, hl i⟩ := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Y, of_apply]
    rw [h2]
    exact single_le_sum (f := fun a => (N * Y) i a ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ (⟨l i, hl i⟩ : Fin n))
  refine h1.trans ((total_mul_le N Y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)))
  have h2 (c c' : C) : (Y * Yᵀ) c c' ^ 2 ≤ ∑ i, Y c i ^ 2 * Y c' i ^ 2 := by
    rw [Matrix.mul_apply]
    by_cases h : ∃ i : Fin n, label v e D (e c) = i
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, transpose_apply, mul_pow]
      · exact single_le_sum (f := fun i => Y c i ^ 2 * Y c' i ^ 2)
          (fun _ _ => by positivity) (mem_univ i)
      · intro j _ hj
        have : Y c j = 0 := by
          simp only [Y, of_apply, rest]
          exact ite_eq_right fun h' => hj (Fin.ext (h'.1.symm.trans hi))
        rw [this, zero_mul]
      · simp
    · have (i : Fin n) : Y c i = 0 := by
        simp only [Y, of_apply, rest]
        exact ite_eq_right fun h' => h ⟨i,h'.1⟩
      simp [this]
  have h3 (i : Fin n) : ∑ c, Y c i ^ 2 ≤ (2^D)⁻¹ := rest_le i.val
  have h4 : ∑ i, ∑ c, Y c i ^ 2 ≤ 1 := by
    rw [sum_comm]
    refine (sum_le_sum fun c _ => ?_).trans hv
    by_cases h : ∃ i : Fin n, label v e D (e c) = i
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i]
      · simp only [Y, of_apply, rest]
        split_ifs
        · rfl
        · simpa using sq_nonneg (v c)
      · intro j _ hj
        have : Y c j = 0 := by
          simp only [Y, of_apply, rest]
          exact ite_eq_right fun h' => hj (Fin.ext (h'.1.symm.trans hi))
        rw [this, zero_pow two_ne_zero]
      · simp
    · have (i : Fin n) : Y c i = 0 := by
        simp only [Y, of_apply, rest]
        exact ite_eq_right fun h' => h ⟨i,h'.1⟩
      simp only [this, zero_pow two_ne_zero, sum_const_zero]
      exact sq_nonneg _
  calc total (Y * Yᵀ) ≤ ∑ c, ∑ c', ∑ i, Y c i ^ 2 * Y c' i ^ 2 :=
        sum_le_sum fun c _ => sum_le_sum fun c' _ => h2 c c'
    _ = ∑ i, (∑ c, Y c i ^ 2) * ∑ c, Y c i ^ 2 := by
        simp only [sum_mul_sum]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        exact sum_congr rfl fun c _ => sum_comm
    _ ≤ ∑ i, (2^D)⁻¹ * ∑ c, Y c i ^ 2 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (h3 i) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (2^D)⁻¹ := by
        rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) h4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
