module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Moment

/-! The far rows, slow/far.md (4): the square function on the side of the columns is smaller than
its cost by a power, in all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Finset Matrix

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
  [DecidableEq R] [DecidableEq C] {ζ C₀ c₀ : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀)

namespace System

/-- The size of the square function before a step. -/
def size (k : ℕ) (ω : Ω) : ℝ := √(total (gram (fun j => S.N j ω) k))

theorem size_nonneg (k : ℕ) (ω : Ω) : 0 ≤ S.size k ω := Real.sqrt_nonneg _

theorem size_zero (ω : Ω) : S.size 0 ω = 0 := by simp [size,gram,total]

theorem size_mono (ω : Ω) {k l : ℕ} (h : k ≤ l) : S.size k ω ≤ S.size l ω :=
  Real.sqrt_le_sqrt (total_sum_mono (range_subset_range.mpr h) fun j => S.N j ω)

theorem size_known {k : ℕ} (hk : k < K) : T.Known k (S.size (k+1)) := fun ω ω' h => by
  have h₁ : gram (fun j => S.N j ω) (k+1) = gram (fun j => S.N j ω') (k+1) :=
    sum_congr rfl fun j hj => by
      have hj' := mem_range.mp hj
      have h₂ : S.N j ω = S.N j ω' := S.N_known j (by omega) ω ω' (T.anti (by omega) h)
      simp only [h₂]
  rw [size,size,h₁]

theorem size_le_costWith {x : Ω → ℝ} (hx : S.Charge x)
    (hc : 0 < c₀) (ω : Ω) : S.size K ω ≤ S.costWith x ω := by
  have h₁ : 0 ≤ (2^i₀)^2 * c₀ * Schatten.norm 4 (S.column ω) :=
    mul_nonneg (by positivity) (Schatten.norm_nonneg _ _)
  have h₂ : 0 ≤ (2^i₀)^2 * x ω := mul_nonneg (by positivity) (hx.nonneg ω)
  have h₃ := Real.sqrt_nonneg (total (S.rowSquare ω))
  have h₄ := Real.sqrt_nonneg (total (S.rough ω))
  have h₅ := sq_nonneg (S.deduct ω)
  have h₆ := sq_nonneg (S.drift ω)
  rw [costWith]
  change S.size K ω ≤ S.size K ω + _ + _ + _ + _ + _ + _
  linarith

theorem size_le_cost (hc : 0 < c₀) (ω : Ω) : S.size K ω ≤ S.cost ω :=
  S.size_le_costWith S.charge hc ω

open scoped Classical in
/-- The first step at which the square function reaches a level. -/
def hit (t : ℝ) (ω : Ω) : ℕ := if h : ∃ j, j < K ∧ t ≤ S.size (j+1) ω then Nat.find h else K

theorem hit_le {t : ℝ} {j : ℕ} (hj : j < K) (ω : Ω) : S.hit t ω ≤ j ↔ t ≤ S.size (j+1) ω := by
  classical
  rw [hit]
  constructor
  · intro h
    split_ifs at h with h₁
    · exact (Nat.find_spec h₁).2.trans (S.size_mono ω (by omega))
    · omega
  · intro h
    have h₁ : ∃ j, j < K ∧ t ≤ S.size (j+1) ω := ⟨j,hj,h⟩
    rw [dite_eq_left h₁]
    exact Nat.find_min' h₁ ⟨hj,h⟩

theorem hit_known (t : ℝ) (j : ℕ) (hj : j < K) : T.Known j fun ω => S.hit t ω ≤ j := fun ω ω' h =>
  propext (by
    have h₁ := S.size_known hj ω ω' h
    exact ((S.hit_le hj ω).trans (by rw [h₁])).trans (S.hit_le hj ω').symm)

theorem size_split (σ : Ω → ℕ) (ω : Ω) (h : σ ω ≤ K) : gram (fun j => S.N j ω) K =
    gram (fun j => S.N j ω) (σ ω) + gram (fun j => S.later σ j ω) K := by
  rw [gram,gram,gram,← sum_range_add_sum_Ico _ h]
  congr 1
  rw [← sum_range_add_sum_Ico (fun j => (S.later σ j ω)ᵀ * S.later σ j ω) h,
    sum_eq_zero (s := range (σ ω)),zero_add]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    rw [S.later_eq h₁ h₂]
  · intro j hj
    rw [S.later_zero (.inl (mem_range.mp hj)),Matrix.mul_zero]

/-- The square function after the level is reached. -/
theorem later_ge {t : ℝ} (ht : 0 < t) {ω : Ω} (h : 2*t < S.size K ω) : S.hit t ω < K ∧
    t < √(total (gram (fun j => S.later (S.hit t) j ω) K)) := by
  have hK : 0 < K := by
    by_contra! h₁
    obtain rfl : K = 0 := by omega
    rw [S.size_zero] at h
    linarith
  have h₁ : S.hit t ω ≤ K-1 := (S.hit_le (by omega) ω).mpr (by
    rw [Nat.sub_add_cancel hK]
    linarith)
  refine ⟨by omega,?_⟩
  have h₂ : S.size (S.hit t ω) ω < t := by
    rcases Nat.eq_zero_or_pos (S.hit t ω) with h₃ | h₃
    · rwa [h₃,S.size_zero]
    · by_contra! h₄
      have h₅ := (S.hit_le (t := t) (j := S.hit t ω - 1) (by omega) ω).mpr
        (by rwa [Nat.sub_add_cancel h₃])
      omega
  have h₃ : S.size K ω ≤ S.size (S.hit t ω) ω +
      √(total (gram (fun j => S.later (S.hit t) j ω) K)) := by
    rw [size,size,root_total,root_total,root_total,S.size_split (S.hit t) ω (by omega)]
    exact Schatten.norm_add_le (by norm_num) _ _
  linarith

end System

theorem prob_or_le (T : Schatten.Tree Ω) (P Q : Ω → Prop) :
    prob T (fun ω => P ω ∨ Q ω) ≤ prob T P + prob T Q := by
  classical
  rw [prob_eq,prob_eq,prob_eq,filter_or,← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun ω _ => (T.pos ω).le)

/-- The level estimate under a pathwise bound on the tested increments. -/
theorem far_level_of_charge {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) : ∃ B > 0,
    ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀) {x : Ω → ℝ},
      S.Charge x → 0 < c₀ →
      ∀ t > 0, prob T (fun ω => 2*t < S.size K ω) ≤
        prob T (fun ω => t < B * ((2:ℝ)^i₀)^(-(ζ/4000)) * S.costWith x ω) +
          B * ((1:ℝ)/2)^((i₀:ℝ)/2) * prob T (fun ω => t ≤ S.size K ω) := by
  classical
  obtain ⟨C₁,hC₁,h₁⟩ := rank_tail_of_charge hζ hζ' hC
  obtain ⟨B₀,hB₀,h₂⟩ := height_sum hζ
  refine ⟨B₀ * C₁ + 4 * C₁,by positivity,fun {Ω} _ {T K R C} _ _ _ _ {c₀ i₀} S {x} hx hc t ht => ?_⟩
  let l : ℝ := B₀ * C₁ * ((2:ℝ)^i₀)^(-(ζ/4000))
  have hl : 0 < l := by positivity
  let d : ℝ := t / l
  have hd : 0 < d := by positivity
  let P (a : ℕ) (ω : Ω) : Prop := S.hit t ω < K ∧ S.costWith x ω ≤ d ∧ 2^a ≤ #{c | height C₁ ζ d i₀ a <
    (gram_hermitian (fun j => S.later (S.hit t) j ω) K).eigenvalues c}
  have h₃ : prob T (fun ω => 2*t < S.size K ω) ≤
      prob T (fun ω => t < l * S.costWith x ω ∨ ∃ a ∈ range (Fintype.card C + 1), P a ω) := by
    refine prob_mono T fun ω hω => ?_
    by_contra! h₄
    obtain ⟨h₅,h₆⟩ := h₄
    have h₇ : S.costWith x ω ≤ d := (le_div_iff₀ hl).mpr (by linarith)
    obtain ⟨h₈,h₉⟩ := S.later_ge ht hω
    have hp : (gram (fun j => S.later (S.hit t) j ω) K).PosSemidef :=
      posSemidef_sum _ fun j _ => Schatten.posSemidef_transpose_mul _
    have k₁ := h₂ (gram_hermitian (fun j => S.later (S.hit t) j ω) K).eigenvalues C₁ d i₀
      hp.eigenvalues_nonneg (by linarith) hd.le fun a ha => by
        by_contra! h₁₀
        exact h₆ a (mem_range.mpr (Nat.lt_succ_of_le ha)) ⟨h₈,h₇,h₁₀⟩
    have k₂ : √(total (gram (fun j => S.later (S.hit t) j ω) K)) =
        √(∑ c, (gram_hermitian (fun j => S.later (S.hit t) j ω) K).eigenvalues c ^ 2) := by
      have k₃ := Schatten.norm_rpow_posSemidef (p := 2) (by norm_num) hp
      simp only [Real.rpow_two] at k₃
      rw [← k₃,root_total,Real.sqrt_sq (Schatten.norm_nonneg _ _)]
    rw [k₂] at h₉
    have k₃ : B₀ * C₁ * ((2:ℝ)^i₀)^(-(ζ/4000)) * d = t := mul_div_cancel₀ t hl.ne'
    rw [k₃] at k₁
    linarith
  have h₄ : prob T (fun ω => t < l * S.costWith x ω ∨ ∃ a ∈ range (Fintype.card C + 1), P a ω) ≤
      prob T (fun ω => t < l * S.costWith x ω) + ∑ a ∈ range (Fintype.card C + 1), prob T (P a) := by
    exact (prob_or_le T _ _).trans (add_le_add le_rfl (prob_exists_le T _ _))
  have h₅ : prob T (fun ω => S.hit t ω < K) ≤ prob T (fun ω => t ≤ S.size K ω) :=
    prob_mono T fun ω hω => ((S.hit_le hω ω).mp le_rfl).trans (S.size_mono ω hω)
  have hp0 := prob_nonneg T fun ω => S.hit t ω < K
  have h₆ : ∑ a ∈ range (Fintype.card C + 1), prob T (P a) ≤
      4 * C₁ * ((1:ℝ)/2)^((i₀:ℝ)/2) * prob T (fun ω => t ≤ S.size K ω) := by
    refine (sum_le_sum fun a _ => h₁ S hx hc hd (S.hit t) (S.hit_known t) a).trans ?_
    rw [← sum_mul,← mul_sum]
    have h₇ := rank_sum_le i₀ (Fintype.card C + 1)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₇ (by linarith)) h₅ hp0 (by positivity)).trans_eq ?_
    ring
  refine (h₃.trans h₄).trans (add_le_add (prob_mono T fun ω hω => hω.trans_le ?_) (h₆.trans ?_))
  · have h₇ : 0 ≤ S.costWith x ω := (S.size_nonneg K ω).trans (S.size_le_costWith hx hc ω)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₇
    linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (prob_nonneg T _)
    have : 0 < B₀ * C₁ := by positivity
    linarith

theorem far_level {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) : ∃ B > 0,
    ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀), 0 < c₀ →
      ∀ t > 0, prob T (fun ω => 2*t < S.size K ω) ≤
        prob T (fun ω => t < B * ((2:ℝ)^i₀)^(-(ζ/4000)) * S.cost ω) +
          B * ((1:ℝ)/2)^((i₀:ℝ)/2) * prob T (fun ω => t ≤ S.size K ω) := by
  obtain ⟨B,hB,h⟩ := far_level_of_charge hζ hζ' hC
  exact ⟨B,hB,fun {Ω} _ {T K R C} _ _ _ _ {c₀ i₀} S => h S S.charge⟩

/-- The far rows in all moments with the cost of onset/jump.md (1). -/
theorem far_rows_of_charge {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀) {x : Ω → ℝ},
      S.Charge x → 0 < c₀ →
      T.mean (fun ω => √(total (S.square ω)) ^ p) ≤
        B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.costWith x ω ^ p) := by
  obtain ⟨B,hB,h⟩ := far_level_of_charge hζ hζ' hC
  let r : ℝ := (1/2)^((1:ℝ)/2)
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr2 (i : ℕ) : ((1:ℝ)/2)^((i:ℝ)/2) = r^i := by
    simp only [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  obtain ⟨i₁,hi₁⟩ := exists_pow_lt_of_lt_one (show 0 < (2^p)⁻¹/2/B by positivity) hr1
  let w (i : ℕ) : ℝ := ((2:ℝ)^i)^(-(ζ/4000))
  have hw (i : ℕ) : 0 < w i := by positivity
  refine ⟨2 * 2^p * B^p + ((w i₁)^p)⁻¹,by positivity,fun {Ω} _ {T K R C} _ _ _ _ {c₀ i₀} S {x} hx hc => ?_⟩
  have hs (ω : Ω) := S.size_nonneg K ω
  have hsc (ω : Ω) := S.size_le_costWith hx hc ω
  have hm : 0 ≤ T.mean fun ω => S.costWith x ω ^ p :=
    Schatten.Tree.mean_nonneg fun ω => Real.rpow_nonneg ((hs ω).trans (hsc ω)) p
  change T.mean (fun ω => S.size K ω ^ p) ≤ _ * ((w i₀)^p * _)
  have hwp : 0 < (w i₀)^p := Real.rpow_pos_of_pos (hw i₀) p
  rcases le_or_gt i₁ i₀ with hi | hi
  · have h₁ := mean_of_level hp T hs (B := fun ω => B * w i₀ * S.costWith x ω)
      (fun ω => mul_nonneg (mul_nonneg hB.le (hw i₀).le) ((hs ω).trans (hsc ω))) fun t ht => by
        refine (h S hx hc t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (prob_nonneg T _)))
        rw [hr2]
        have h₂ := (pow_le_pow_of_le_one hr.le hr1.le hi).trans hi₁.le
        rw [le_div_iff₀ hB] at h₂
        linarith
    have h₂ : T.mean (fun ω => (B * w i₀ * S.costWith x ω) ^ p) =
        B^p * (w i₀)^p * T.mean fun ω => S.costWith x ω ^ p := by
      rw [← T.mean_mul]
      congr 1
      funext ω
      rw [Real.mul_rpow (mul_nonneg hB.le (hw i₀).le) ((hs ω).trans (hsc ω)),
        Real.mul_rpow hB.le (hw i₀).le]
    rw [h₂] at h₁
    refine h₁.trans ?_
    have h₃ : 0 ≤ ((w i₁)^p)⁻¹ * ((w i₀)^p * T.mean fun ω => S.costWith x ω ^ p) := by
      have := Real.rpow_pos_of_pos (hw i₁) p
      positivity
    rw [add_mul]
    linarith
  · have h₁ : T.mean (fun ω => S.size K ω ^ p) ≤ T.mean fun ω => S.costWith x ω ^ p :=
      Schatten.Tree.mean_mono fun ω => Real.rpow_le_rpow (hs ω) (hsc ω) hp.le
    have h₂ : (w i₁)^p ≤ (w i₀)^p := by
      refine Real.rpow_le_rpow (hw i₁).le ?_ hp.le
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      exact pow_le_pow_right₀ (by norm_num) hi.le
    have h₃ : 1 ≤ ((w i₁)^p)⁻¹ * (w i₀)^p := by
      rw [← div_eq_inv_mul,one_le_div (Real.rpow_pos_of_pos (hw i₁) p)]
      exact h₂
    have h₄ := le_mul_of_one_le_left hm h₃
    have h₅ : 0 ≤ 2 * 2^p * B^p * ((w i₀)^p * T.mean fun ω => S.costWith x ω ^ p) := by positivity
    rw [add_mul]
    linarith

/-- The far rows in all moments. -/
theorem far_rows {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] {c₀ : ℝ} {i₀ : ℕ} (S : System T K R C ζ C₀ c₀ i₀), 0 < c₀ →
      T.mean (fun ω => √(total (S.square ω)) ^ p) ≤
        B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.cost ω ^ p) := by
  obtain ⟨B,hB,h⟩ := far_rows_of_charge hζ hζ' hC hp
  exact ⟨B,hB,fun {Ω} _ {T K R C} _ _ _ _ {c₀ i₀} S => h S S.charge⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
