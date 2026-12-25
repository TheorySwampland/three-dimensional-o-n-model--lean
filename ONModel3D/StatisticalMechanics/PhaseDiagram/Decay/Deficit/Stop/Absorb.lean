module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Lambda
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment
public import Mathlib.Algebra.Order.Field.GeomSum

/-! The absorption of the common constant and the probability of the stops, positive/controller.md,
the section on domination and absorption, with the dyadic labels of positive/ladder.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset

/-- A family of finite quantities which is small whenever it has a common bound. -/
theorem absorb {ι : Type} [Finite ι] {x θ : ι → ℝ} {m : ι → ℕ} (hm : ∀ i, m i ≠ 0)
    (hx : ∀ i, 0 ≤ x i) (hθ : ∀ i, 0 < θ i) {ε : ℝ} (hε : ε < 1)
    (h : ∀ B ≥ (1:ℝ), (∀ i, x i ≤ B^(m i) * θ i) → ∀ i, x i ≤ ε * B^(m i) * θ i) (i : ι) :
    x i ≤ ε * θ i := by
  classical
  let y (i : ι) : ℝ := (x i / θ i) ^ ((m i : ℝ)⁻¹)
  have hy (i : ι) : 0 ≤ x i / θ i := div_nonneg (hx i) (hθ i).le
  have hy' (i : ι) : y i ^ m i = x i / θ i := Real.rpow_inv_natCast_pow (hy i) (hm i)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨i₀,hi₀⟩ := Finite.exists_max y
  let B := max 1 (y i₀)
  have hB : 1 ≤ B := le_max_left _ _
  have h₁ (i : ι) : x i ≤ B^(m i) * θ i := by
    rw [← div_le_iff₀ (hθ i),← hy' i]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (hy i) _) ((hi₀ i).trans (le_max_right _ _)) _
  have h₂ : B = 1 := by
    by_contra h₃
    have h₄ : 1 < y i₀ := by
      by_contra! h₄
      exact h₃ (max_eq_left h₄)
    have h₅ : B = y i₀ := max_eq_right h₄.le
    have h₆ := h B hB h₁ i₀
    have h₇ : 0 < B^(m i₀) * θ i₀ := mul_pos (by positivity) (hθ i₀)
    have h₈ : x i₀ = B^(m i₀) * θ i₀ := by
      rw [h₅,hy',div_mul_cancel₀ _ (hθ i₀).ne']
    rw [h₈] at h₆
    nlinarith
  have h₃ := h B hB h₁ i
  rwa [h₂,one_pow,mul_one] at h₃

variable {Ω : Type} [Fintype Ω]

/-- The Markov inequality for a moment. -/
theorem prob_le_moment (T : Tree Ω) {p : ℝ} (hp : 0 < p) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {t : ℝ}
    (ht : 0 < t) : Row.prob T (fun ω => t ≤ X ω) ≤ (T.moment p X / t) ^ p := by
  classical
  have h₁ := T.moment_rpow hp X
  rw [Real.div_rpow (T.moment_nonneg p X) ht.le,h₁,le_div_iff₀ (Real.rpow_pos_of_pos ht p),
    Row.prob_eq,sum_mul,Tree.mean]
  refine (sum_le_sum fun ω hω => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun ω _ _ => mul_nonneg (T.pos ω).le (Real.rpow_nonneg (abs_nonneg _) _))
  refine mul_le_mul_of_nonneg_left ?_ (T.pos ω).le
  rw [abs_of_nonneg (hX ω)]
  exact Real.rpow_le_rpow ht.le (mem_filter.mp hω).2 hp.le

/-- The probability that one of finitely many quantities reaches its threshold. -/
theorem prob_reach_le (T : Tree Ω) {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {X : ι → Ω → ℝ} (hX : ∀ i ω, 0 ≤ X i ω) {t a : ι → ℝ} (ht : ∀ i, 0 < t i)
    (h : ∀ i, T.moment (p i) (X i) ≤ a i * t i) :
    Row.prob T (fun ω => ∃ i, t i ≤ X i ω) ≤ ∑ i, a i ^ p i := by
  classical
  have h₁ : Row.prob T (fun ω => ∃ i, t i ≤ X i ω) ≤ ∑ i, Row.prob T fun ω => t i ≤ X i ω := by
    simp only [Row.prob_eq,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have h0 (i : ι) : 0 ≤ if t i ≤ X i ω then T.weight ω else 0 := by
      split_ifs
      exacts [(T.pos ω).le,le_rfl]
    split_ifs with h₂
    · obtain ⟨i,hi⟩ := h₂
      refine le_trans ?_ (single_le_sum (fun i _ => h0 i) (mem_univ i))
      rw [ite_eq_left hi]
    · exact sum_nonneg fun i _ => h0 i
  refine h₁.trans (sum_le_sum fun i _ => (prob_le_moment T (hp i) (hX i) (ht i)).trans ?_)
  exact Real.rpow_le_rpow (div_nonneg (T.moment_nonneg _ _) (ht i).le)
    ((div_le_iff₀ (ht i)).mpr (h i)) (hp i).le

/-- The dyadic labels up to a level: a level and a cell of the level. -/
abbrev Label (k₀ : ℕ) : Type := Σ k : Fin (k₀+1), Fin (2^k.val)

/-- The relative width of a label. -/
def Label.width {k₀ : ℕ} (I : Label k₀) : ℝ := (1/2)^I.1.val

theorem Label.width_pos {k₀ : ℕ} (I : Label k₀) : 0 < I.width := by
  rw [width]
  positivity

theorem Label.width_le {k₀ : ℕ} (I : Label k₀) : I.width ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The powers of the widths are summable from the second on. -/
theorem Label.sum_width (k₀ : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∑ I : Label k₀, I.width ^ q ≤ 2 := by
  rw [Fintype.sum_sigma]
  have h₁ (k : Fin (k₀+1)) : ∑ j : Fin (2^k.val), Label.width (⟨k,j⟩ : Label k₀) ^ q ≤ (1/2)^k.val := by
    simp only [Label.width]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₂ : (((1:ℝ)/2)^k.val) ^ q ≤ (((1:ℝ)/2)^k.val) ^ (2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hq
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
    rw [Real.rpow_two,← pow_mul]
    push_cast
    rw [mul_comm k.val 2,pow_mul,← mul_pow]
    norm_num
  refine (sum_le_sum fun k _ => h₁ k).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => ((1:ℝ)/2)^k) (k₀+1),geom_sum_eq (by norm_num)]
  have h₄ : (0:ℝ) ≤ (1/2)^(k₀+1) := by positivity
  have h₅ : (((1:ℝ)/2)^(k₀+1) - 1) / (1/2 - 1) = 2 * (1 - (1/2)^(k₀+1)) := by ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
