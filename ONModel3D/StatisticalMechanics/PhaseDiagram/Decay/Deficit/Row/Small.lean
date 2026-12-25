module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Variation

/-! The deduction on few directions. The segments of times on which it has a small cost
give an additional factor, which the estimate by the number of the directions does not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel top singular singular_nonneg norm_rpow exists_svd sum_average_rpow_le)

variable {R C J Λ Λ' T : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype Λ] [Fintype Λ']
  [Fintype T] [DecidableEq R] [DecidableEq C]


/-- The images of a Bessel system under the transposed matrix. -/
theorem sum_image_rpow_le {ι : Type} [Fintype ι] {p : ℝ} (hp : 2 ≤ p) (U : Matrix T R ℝ)
    {x : ι → T → ℝ} (hx : Bessel x) :
    ∑ k, (∑ ρ, (Uᵀ *ᵥ x k) ρ ^ 2) ^ (p/2) ≤ Schatten.norm p U ^ p := by
  obtain ⟨u,v,hu,hv,hU,-⟩ := exists_svd U
  rw [norm_rpow (by linarith)]
  have h1 (k : ι) : ∑ ρ, (Uᵀ *ᵥ x k) ρ ^ 2 ≤ ∑ a, (u a ⬝ᵥ x k)^2 * singular U a ^ 2 := by
    have h2 : Uᵀ *ᵥ x k = ∑ a, (singular U a * (u a ⬝ᵥ x k)) • v a := by
      conv_lhs => rw [hU]
      rw [transpose_sum, sum_mulVec]
      refine sum_congr rfl fun a _ => ?_
      rw [transpose_smul, transpose_vecMulVec, smul_mulVec, vecMulVec_mulVec, mul_smul]
      congr 1
      ext ρ
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
      exact mul_comm _ _
    rw [h2]
    refine (synthesis hv _).trans (le_of_eq (sum_congr rfl fun a _ => by ring))
  refine (sum_le_sum fun k _ => Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) (h1 k)
    (by linarith)).trans ((sum_average_rpow_le (by linarith) (W := fun k a => (u a ⬝ᵥ x k)^2)
      (fun _ _ => sq_nonneg _) (fun k => (hu (x k)).trans (hx.self_le k)) (fun a => ?_)
      (fun a => sq_nonneg (singular U a))).trans (le_of_eq (sum_congr rfl fun a _ => ?_)))
  · refine le_trans (le_of_eq (sum_congr rfl fun k _ => by rw [dotProduct_comm]))
      ((hx (u a)).trans (hu.self_le a))
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (singular_nonneg U a)]
    congr 1; push_cast; ring

open scoped Classical in
/-- The rows of one segment. -/
def rows {B : Type} (seg : T → B) (U : Matrix T R ℝ) (μ : B) : Matrix T R ℝ :=
  Matrix.of fun i => if seg i = μ then U i else 0

/-- The division of the rows. -/
theorem sum_rows_le {B : Type} [Fintype B] {p : ℝ} (hp : 2 ≤ p) (seg : T → B) (U : Matrix T R ℝ) :
    ∑ μ, Schatten.norm p (rows seg U μ) ^ p ≤ Schatten.norm p U ^ p := by
  classical
  have h0 (μ : B) := exists_svd (rows seg U μ)
  choose x y hx hy _ hs using h0
  let z : B × R → T → ℝ := fun k i => if seg i = k.1 then x k.1 k.2 i else 0
  have hz : Bessel z := fun w => by
    rw [Fintype.sum_prod_type]
    have h1 (μ : B) (a : R) : z (μ,a) ⬝ᵥ w = x μ a ⬝ᵥ fun i => if seg i = μ then w i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [z]; split_ifs <;> simp
    simp only [h1]
    refine (sum_le_sum fun μ _ => hx μ _).trans (le_of_eq ?_)
    simp only [dot_self]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (seg i)]
    · simp
    · intro μ _ hμ; simp [hμ.symm]
    · simp
  refine le_trans ?_ (sum_image_rpow_le hp U hz)
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun μ _ => ?_
  rw [norm_rpow (by linarith)]
  refine sum_le_sum fun a _ => ?_
  have h1 : singular (rows seg U μ) a = (Uᵀ *ᵥ z (μ,a)) ⬝ᵥ y μ a := by
    rw [hs μ a, mulVec_transpose, ← dotProduct_mulVec]
    refine sum_congr rfl fun i _ => ?_
    simp only [z, rows, mulVec, dotProduct, of_apply]
    split_ifs <;> simp
  have h2 : singular (rows seg U μ) a ^ 2 ≤ ∑ ρ, (Uᵀ *ᵥ z (μ,a)) ρ ^ 2 := by
    rw [h1]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_of_le_one_right
      (sum_nonneg fun _ _ => sq_nonneg _) ?_)
    rw [← dot_self]; exact (hy μ).self_le a
  calc singular (rows seg U μ) a ^ p = (singular (rows seg U μ) a ^ 2) ^ (p/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (singular_nonneg _ a)]
        congr 1; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) h2 (by linarith)

theorem op_norm {q : ℕ} (hq : q ≠ 0) (U : Matrix T R ℝ) : Op U (Schatten.norm q U ^ 2) := by
  obtain ⟨x,y,hx,hy,hU,-⟩ := exists_svd U
  conv => arg 1; rw [hU]
  exact op_sum hx hy (sq_nonneg _) fun i =>
    pow_le_pow_left₀ (singular_nonneg U i) ((singular_le hq le_rfl).2 i) 2

variable {A : ℕ → Matrix R R ℝ} {β : ℝ} {lab : ℕ → Λ × Λ'} {X : Matrix C J ℝ} {lo hi : J → ℕ}
  {K u : ℕ} {G : ℕ → Matrix R C ℝ}

omit [Fintype J] [Fintype Λ] [Fintype Λ'] [DecidableEq C] in
/-- One rectangle without removed rows. -/
theorem part_sq_le [DecidableEq Λ] [DecidableEq Λ'] {q : ℕ} (hq : q ≠ 0) (hu : u ≤ K) (h1 : ∀ j < K, gate A β j = 1)
    {time : T → ℕ} {U : Matrix T R ℝ} {V : Matrix T C ℝ} (B : Λ) (μ : Λ')
    (hG : ∀ j < u, lab j = (B,μ) → ¬ Stop lab j → G j = timed time U V j) (l : J) :
    ∑ ρ, part A β lab X lo hi u G (l,(B,μ),ρ) ^ 2 ≤
      Schatten.norm q (rows (fun i => (lab (time i)).2) U μ) ^ 2 *
        ∑ i, if lab (time i) = (B,μ) then (V *ᵥ X.col l) i ^ 2 else 0 := by
  classical
  let w : T → ℝ := fun i => cutoff (fun i => Usable lab u B (time i)) (fun i => (lab (time i)).2)
    time lo hi X V i (l,μ)
  have hw (i : T) (h : w i ≠ 0) : lab (time i) = (B,μ) ∧ time i < u ∧
      w i = (V *ᵥ X.col l) i := by
    simp only [w, cutoff, of_apply] at h ⊢
    split_ifs at h ⊢ with h2
    · exact ⟨Prod.ext h2.1.1 h2.2.1, h2.1.2.2, rfl⟩
    · exact absurd rfl h
  have h2 (ρ : R) : part A β lab X lo hi u G (l,(B,μ),ρ) =
      ((rows (fun i => (lab (time i)).2) U μ)ᵀ *ᵥ w) ρ := by
    have h3 : part A β lab X lo hi u G (l,(B,μ),ρ) =
        part A β lab X lo hi u (timed time U V) (l,(B,μ),ρ) := by
      refine sum_congr rfl fun j hj => ?_
      by_cases h4 : (lo l ≤ j ∧ j < hi l) ∧ lab j = (B,μ) ∧ ¬ Stop lab j
      · rw [ite_eq_left h4, ite_eq_left h4, hG j (mem_range.mp hj) h4.2.1 h4.2.2]
      · rw [ite_eq_right h4, ite_eq_right h4]
    rw [h3, part_timed, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    change (gate A β (time i) *ᵥ U i) ρ * w i = rows (fun i => (lab (time i)).2) U μ i ρ * w i
    by_cases h5 : w i = 0
    · rw [h5, mul_zero, mul_zero]
    · obtain ⟨h6,h7,-⟩ := hw i h5
      have h8 : rows (fun i => (lab (time i)).2) U μ i = U i := by
        simp only [rows]
        exact ite_eq_left (by rw [h6])
      rw [h1 _ (h7.trans_le hu), one_mulVec, h8]
  simp only [h2]
  refine ((op_norm hq _).transpose (sq_nonneg _) w).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg _))
  by_cases h5 : w i = 0
  · rw [h5, zero_pow two_ne_zero]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · obtain ⟨h6,-,h7⟩ := hw i h5
    rw [ite_eq_left h6, h7]

/-- The deduction on few directions, for segments of small cost. -/
theorem factors_small (hu : u ≤ K) (h1 : ∀ j < K, gate A β j = 1) {c η φ : ℝ} (hφ : 0 < φ)
    (hG : Factors K G (fun j => j < K) c)
    (hc : ∀ μ, Factors K G (fun j => j < K ∧ (lab j).2 = μ ∧ ¬ Stop lab j) η) :
    ∑ p, part A β lab X lo hi u G p ^ 2 ≤
      (Fintype.card Λ * ((c/φ)^7 * η^2) + φ^2) * total X := by
  classical
  obtain ⟨T,_,time,U,V,ht,hG,hUV⟩ := hG
  let ν : Λ' → ℝ := fun μ => Schatten.norm 7 (rows (fun i => (lab (time i)).2) U μ)
  let v := Schatten.norm 8 V
  have hν (μ) : 0 ≤ ν μ := Schatten.norm_nonneg _ _
  have hv : 0 ≤ v := Schatten.norm_nonneg _ _
  let big : Finset Λ' := {μ | φ < ν μ * v}
  have hbig : (#big : ℝ) * φ^7 ≤ c^7 := by
    have h2 := sum_rows_le (p := 7) (by norm_num) (fun i => (lab (time i)).2) U
    have h3 (x : ℝ) : x ^ (7:ℝ) = x^7 := by exact_mod_cast Real.rpow_natCast x 7
    simp only [h3] at h2
    calc (#big : ℝ) * φ^7 ≤ ∑ μ ∈ big, (ν μ * v)^7 := by
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun μ hμ =>
            pow_le_pow_left₀ hφ.le (mem_filter.mp hμ).2.le 7
      _ ≤ ∑ μ, (ν μ * v)^7 := sum_le_univ_sum_of_nonneg fun μ => by
          have := hν μ; positivity
      _ = (∑ μ, ν μ ^ 7) * v^7 := by simp only [mul_pow, sum_mul]
      _ ≤ Schatten.norm 7 U ^ 7 * v^7 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (Schatten.norm 7 U * v)^7 := (mul_pow _ _ _).symm
      _ ≤ c^7 := pow_le_pow_left₀ (mul_nonneg (Schatten.norm_nonneg _ _) hv) hUV 7
  let g : J → ℝ := fun l => ∑ a, X.col l a ^ 2
  have hg (l) : 0 ≤ g l := sum_nonneg fun _ _ => sq_nonneg _
  have h2 (l : J) (B : Λ) (μ : Λ') : ∑ ρ, part A β lab X lo hi u G (l,(B,μ),ρ) ^ 2 ≤
      η^2 * g l := by
    obtain ⟨T',_,time',U',V',-,hG',hUV'⟩ := hc μ
    refine (part_sq_le (q := 7) (by norm_num) hu h1 (time := time') (U := U') (V := V') B μ
      (fun j hj h3 h4 => hG' j ⟨hj.trans_le hu, by rw [h3], h4⟩) l).trans ?_
    have h3 : ∑ i, (if lab (time' i) = (B,μ) then (V' *ᵥ X.col l) i ^ 2 else 0) ≤
        Schatten.norm (8:ℕ) V' ^ 2 * g l := by
      refine le_trans (sum_le_sum fun i _ => ?_) (op_norm (by norm_num) V' (X.col l))
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have h4 : Schatten.norm (7:ℕ) (rows (fun i => (lab (time' i)).2) U' μ) ≤ Schatten.norm 7 U' := by
      have h5 := sum_rows_le (p := 7) (by norm_num) (fun i => (lab (time' i)).2) U'
      have h6 := (single_le_sum (f := fun μ => Schatten.norm 7
        (rows (fun i => (lab (time' i)).2) U' μ) ^ (7:ℝ))
        (fun _ _ => Real.rpow_nonneg (Schatten.norm_nonneg _ _) _) (mem_univ μ)).trans h5
      exact_mod_cast (Real.rpow_le_rpow_iff (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _)
        (by norm_num)).mp h6
    have h5 : Schatten.norm ((8:ℕ):ℝ) V' = Schatten.norm 8 V' := by norm_num
    rw [h5] at h3
    calc _ ≤ Schatten.norm 7 U' ^ 2 * (Schatten.norm 8 V' ^ 2 * g l) :=
          mul_le_mul (pow_le_pow_left₀ (Schatten.norm_nonneg _ _) h4 2) h3
            (sum_nonneg fun i _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) (sq_nonneg _)
      _ = (Schatten.norm 7 U' * Schatten.norm 8 V')^2 * g l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Schatten.norm_nonneg _ _)
          (Schatten.norm_nonneg _ _)) hUV' 2) (hg l)
  have h3 (l : J) (B : Λ) (μ : Λ') (hμ : μ ∉ big) : ∑ ρ, part A β lab X lo hi u G (l,(B,μ),ρ) ^ 2 ≤
      ν μ ^ 2 * ∑ i, if lab (time i) = (B,μ) then (V *ᵥ X.col l) i ^ 2 else 0 := by
    have h4 := part_sq_le (q := 7) (lab := lab) (X := X) (lo := lo) (hi := hi) (by norm_num) hu h1
      (time := time) (U := U) (V := V) B μ (fun j hj _ _ => hG j (hj.trans_le hu)) l
    have h5 : Schatten.norm ((7:ℕ):ℝ) (rows (fun i => (lab (time i)).2) U μ) = ν μ := by
      simp only [ν]; norm_num
    rwa [h5] at h4
  have h4 (l : J) : ∑ q : Λ × Λ', ∑ ρ, part A β lab X lo hi u G (l,q,ρ) ^ 2 ≤
      (Fintype.card Λ * ((c/φ)^7 * η^2) + φ^2) * g l := by
    let y : T → ℝ := fun i => (V *ᵥ X.col l) i ^ 2
    have hy : ∑ i, y i ≤ v^2 * g l := by
      have := op_norm (q := 8) (by norm_num) V (X.col l)
      have h5 : Schatten.norm ((8:ℕ):ℝ) V = v := by simp only [v]; norm_num
      rwa [h5] at this
    have hy0 (i) : 0 ≤ y i := sq_nonneg _
    have h5 (q : Λ × Λ') : ∑ ρ, part A β lab X lo hi u G (l,q,ρ) ^ 2 ≤
        (if q.2 ∈ big then η^2 * g l else 0) +
          (if v = 0 then 0 else (φ/v)^2) * ∑ i, if lab (time i) = q then y i else 0 := by
      have h0 : 0 ≤ ∑ i, if lab (time i) = q then y i else 0 := sum_nonneg fun i _ => by
        split_ifs; exacts [hy0 i, le_rfl]
      obtain ⟨B,μ⟩ := q
      by_cases h6 : μ ∈ big
      · rw [ite_eq_left h6]
        refine (h2 l B μ).trans (le_add_of_nonneg_right (mul_nonneg ?_ h0))
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      · rw [ite_eq_right h6, zero_add]
        refine (h3 l B μ h6).trans ?_
        by_cases h7 : v = 0
        · have h8 : ∑ i, y i = 0 := le_antisymm (by simpa [h7] using hy) (sum_nonneg fun i _ => hy0 i)
          have h9 (i) : y i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hy0 i).mp h8 i (mem_univ i)
          rw [ite_eq_left h7, zero_mul]
          refine (mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)).le
          have := h9 i
          simp only [y] at this
          rw [this, ite_self]
        · rw [ite_eq_right h7]
          have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm h7)
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hν μ) ?_ 2) h0
          rw [le_div_iff₀ hv']
          exact not_lt.mp fun h8 => h6 (mem_filter.mpr ⟨mem_univ _, h8⟩)
    refine (sum_le_sum fun q _ => h5 q).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    have h6 : ∑ q : Λ × Λ', (if q.2 ∈ big then η^2 * g l else 0) =
        Fintype.card Λ * (#big * (η^2 * g l)) := by
      rw [Fintype.sum_prod_type]
      simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ]
    have h7 : (#big : ℝ) ≤ (c/φ)^7 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; exact hbig
    have h8 : (if v = 0 then 0 else (φ/v)^2) * ∑ i, y i ≤ φ^2 * g l := by
      split_ifs with h9
      · rw [zero_mul]; exact mul_nonneg (sq_nonneg _) (hg l)
      · refine (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans (le_of_eq ?_)
        field_simp
    rw [h6]
    have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7
      (mul_nonneg (sq_nonneg η) (hg l))) (Nat.cast_nonneg (α := ℝ) (Fintype.card Λ))
    linarith
  have h5 : total X = ∑ l, g l := by rw [← total_transpose]; rfl
  rw [Fintype.sum_prod_type, h5, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [Fintype.sum_prod_type]
  exact h4 l

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
