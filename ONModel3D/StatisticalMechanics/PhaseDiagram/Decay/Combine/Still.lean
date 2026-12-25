module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Halve
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Instance
import Mathlib.Tactic.Linarith

/-! Intervals of scales on which the Laplace windows stay close for all sources near
the origin, in the seminorm of summable/interval.md. A failure costs a fixed mass
against one logarithm by summable/triangle.md (1), and a still interval remains still,
with a larger constant, over a fixed number of further scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Duration (Window)
open Ratio (relative IsSource wave step)
open Ratio.Far (level level_split)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- All windows from the scale `a` to the scale `b` are `κ`-close to the first one for
every source in the box of radius `2 ^ a / 1000`. -/
def Still (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (κ : ℝ) (a b : ℕ) : Prop :=
  ∀ l, a ≤ l → l ≤ b → ∀ p, IsSource p (2 ^ a / 1000) → level i j ν p (wave l - wave a) ≤ κ

/-- The single steps have a summable cost, summable/interval.md (2). -/
def Step (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ μ : ℕ → ℝ, Summable μ ∧ Ratio.Single i j ν μ

/-- The second charge is almost constant between distant ends of a still interval. -/
def Constant (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, Still i j ν κ m n →
    |relative i j ν n / relative i j ν m - 1| ≤ δ

/-- One comparison of the fourth arm masses between distant ends of a still interval. -/
def Onward (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ M n₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ m ≥ n₀, ∀ n ≥ m + M, Still i j ν κ m n →
    floor i j ν a b C m ≤ K * floor i j ν a b C n

/-- The comparison of reconnect/backward.md between distant ends of a still interval with
almost equal second charges. It is weaker than `Backward`. -/
def Inward (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ M n₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ m ≥ n₀, ∀ n ≥ m + M,
    Still i j ν κ m n → |relative i j ν n / relative i j ν m - 1| ≤ δ →
      floor i j ν a b C m ≤ K * floor i j ν a b C n

theorem inward_of_backward {a b C : ℝ} (hb : Backward i j ν a b C) : Inward i j ν a b C := by
  obtain ⟨δ, hδ, M, n₀, K, hK, hb⟩ := hb
  exact ⟨δ, hδ, 1, one_pos, M, n₀, K, hK, fun m hm n hn _ hu => hb m hm n hn hu⟩

theorem Still.mono {κ κ' : ℝ} {a b c : ℕ} (h : Still i j ν κ a b) (hκ : κ ≤ κ') (hc : c ≤ b) :
    Still i j ν κ' a c :=
  fun l hl hlc p hp => (h l hl (hlc.trans hc) p hp).trans hκ

theorem onward_of_constant {a b C : ℝ} (hc : Constant i j ν) (hb : Inward i j ν a b C) :
    Onward i j ν a b C := by
  obtain ⟨δ, hδ, κ, hκ, M, n₀, K, hK, hb⟩ := hb
  obtain ⟨κ', hκ', M', n₁, hc⟩ := hc δ hδ
  exact ⟨min κ κ', lt_min hκ hκ', max M M', max n₀ n₁, K, hK, fun m hm n hn hs =>
    hb m ((le_max_left _ _).trans hm) n (by omega) (hs.mono (min_le_left _ _) le_rfl)
      (hc m ((le_max_right _ _).trans hm) n (by omega) (hs.mono (min_le_right _ _) le_rfl))⟩

theorem level_zero (p : Window) : level i j ν p 0 = 0 := by
  have h₁ : Ratio.defect i j ν p 0 0 = 0 := by
    rw [← Ratio.defectForm_apply, map_zero]
  have h₂ : Duration.two i j ν p 0 = 0 := by rw [← Ratio.twoMap_apply, map_zero]
  rw [level, h₁, h₂]
  norm_num

theorem still_refl {κ : ℝ} (hκ : 0 ≤ κ) (a : ℕ) : Still i j ν κ a a := by
  intro l hl hl' p _
  rw [le_antisymm hl' hl, sub_self, level_zero]
  exact hκ

/-- The triangle inequality with explicit constants. -/
theorem triangle_le (hp : Ratio.Positive i j ν) {p : Window} (hp₀ : 0 ≤ p) (f g : Window) :
    level i j ν p g ≤ 3 / 2 * level i j ν p f + 3 * level i j ν p (g - f) := by
  have h := level_split hp hp₀ f g (1 / 2)
  linarith

/-- A fixed number of late steps is negligible for all inner sources. -/
theorem short (hp : Ratio.Positive i j ν) (hs : Step i j ν) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ a ≥ j₀, ∀ b ≥ a, ∀ k ≤ M, ∀ p, IsSource p (2 ^ a / 1000) →
      level i j ν p (wave (b + k) - wave b) ≤ ε := by
  obtain ⟨μ, sμ, C, hC, hs⟩ := hs
  have ht := (sμ.tendsto_atTop_zero.const_mul (2 * C))
  rw [mul_zero] at ht
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds
    (by positivity : 0 < ε / 5 ^ M)))
  refine ⟨j₀, fun a ha b hb k hk p hpa => ?_⟩
  have hone (l : ℕ) (hl : a ≤ l) : level i j ν p (step l) ≤ ε / 5 ^ M := by
    have hpl : IsSource p (2 ^ l / 1000) :=
      hpa.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos hl))
    obtain ⟨h₁, h₂⟩ := hs p l hpl
    have h₃ := h₂ (l + 1) (Nat.le_succ l)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h₃
    have h₄ := h₁ l le_rfl
    have h₅ := hj l (ha.trans hl)
    change Ratio.defect i j ν p (step l) (step l) +
      Duration.two i j ν p (wave (l + 1) - wave l) ^ 2 ≤ _
    linarith
  have h : level i j ν p (wave (b + k) - wave b) ≤ 5 ^ k * (ε / 5 ^ M) := by
    have he : 0 < ε / 5 ^ M := by positivity
    clear hk
    induction k with
    | zero => rw [add_zero, sub_self, level_zero]; positivity
    | succ k ih =>
      have h₁ := triangle_le hp hpa.nonneg (wave (b + k) - wave b) (wave (b + (k + 1)) - wave b)
      rw [sub_sub_sub_cancel_right] at h₁
      have h₂ : level i j ν p (wave (b + (k + 1)) - wave (b + k)) ≤ ε / 5 ^ M :=
        hone (b + k) (hb.trans (Nat.le_add_right _ _))
      have h₃ : ε / 5 ^ M ≤ 5 ^ k * (ε / 5 ^ M) :=
        le_mul_of_one_le_left he.le (one_le_pow₀ (by norm_num))
      rw [pow_succ]
      linarith
  refine h.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) hε.le

theorem still_extend (hp : Ratio.Positive i j ν) (hs : Step i j ν) {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    ∃ j₀, ∀ a ≥ j₀, ∀ b ≥ a, Still i j ν κ a b → Still i j ν (2 * κ) a (b + M) := by
  obtain ⟨j₀, hj⟩ := short hp hs M (by positivity : 0 < κ / 6)
  refine ⟨j₀, fun a ha b hb h l hl hl' p hpa => ?_⟩
  rcases le_total l b with h₁ | h₁
  · linarith [h l hl h₁ p hpa]
  · have h₂ := triangle_le hp hpa.nonneg (wave b - wave a) (wave l - wave a)
    rw [sub_sub_sub_cancel_right] at h₂
    have h₃ := hj a ha b hb (l - b) (by omega) p hpa
    rw [Nat.add_sub_cancel' h₁] at h₃
    linarith [h b hb le_rfl p hpa]

/-- The cost of an interval which is not still. -/
theorem segment_of_interval (hp : Ratio.Positive i j ν) (hs : Step i j ν) (hi : Interval i j ν) :
    ∃ μ : ℕ → ℝ, (∀ l, 0 ≤ μ l) ∧ Summable μ ∧ ∀ κ > 0, ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a,
      ¬ Still i j ν κ a b → c ≤ Real.log (2 + (b - a : ℕ)) * ∑ l ∈ Finset.Ico a b, μ l := by
  obtain ⟨μ, hμ, sμ, C, hC, hi⟩ := hi
  refine ⟨μ, hμ, sμ, fun κ hκ => ⟨κ / (2 * C), by positivity, ?_⟩⟩
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * C / κ)
  obtain ⟨j₁, hj₁⟩ := short hp hs L hκ
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hi
  refine ⟨max j₀ j₁, fun a ha b _ hn => ?_⟩
  unfold Still at hn
  push Not at hn
  obtain ⟨l, hal, hlb, p, hpa, hl⟩ := hn
  have hLl : L ≤ l - a := by
    by_contra! h
    have h₁ := hj₁ a ((le_max_right _ _).trans ha) a le_rfl (l - a) h.le p hpa
    rw [Nat.add_sub_cancel' hal] at h₁
    exact h₁.not_gt hl
  have h₁ := cost_of_long hC hκ (hL.trans (by exact_mod_cast hLl))
    (hl.le.trans (hj₀ a ((le_max_left _ _).trans ha) p l hpa hal))
  refine h₁.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun k _ => hμ k)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (b - a)])))
  · refine Real.log_le_log (by positivity) (by gcongr)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hlb) fun k _ _ => hμ k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
