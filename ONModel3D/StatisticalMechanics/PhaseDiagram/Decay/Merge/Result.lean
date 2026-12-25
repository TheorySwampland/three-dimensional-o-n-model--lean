module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge.Gap
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Linear growth of the loss from a gain at the fast records and the
growth from the wide records, non-gaussianity/summable/strict.md. The loss
is almost increasing, a small error per step is absorbed by `η`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge

open Filter

variable {b D : ℕ → ℝ} {η δ ε : ℝ} {k j₀ : ℕ}

/-- The fast level only increases at fast records, which pay for it. -/
theorem fast_count (hb : ∀ j, 0 < b j) (hm : Antitone b) (hδ : 0 < δ) (hη' : η < 1/10) {J : ℕ}
    {S : ℝ} (hS : ∀ i ≤ J, level (1+η) b i ≤ S) (drift : ∀ j ≥ J, -ε ≤ D (j+1) - D j)
    (hε : 0 ≤ ε) (fast : ∀ j ≥ J, Fast η b j → δ ≤ D (j+1) - D j) {m : ℕ} (hJ : J ≤ m) :
    ∀ i ≤ m, level (1+η) b i ≤ S + 2/δ * (D (m+1) - D J + ε * ((m:ℝ) + 1 - J)) := by
  have hA : 0 < 2/δ := by positivity
  induction m, hJ using Nat.le_induction with
  | base =>
    intro i hi
    have h1 := mul_nonneg hA.le (neg_le_iff_add_nonneg.mp (drift J le_rfl))
    have h2 := hS i hi
    rw [add_sub_cancel_left, mul_one]
    linarith
  | succ m hJm ih =>
    have hd := drift (m+1) (by omega)
    have h1 := mul_nonneg hA.le (neg_le_iff_add_nonneg.mp hd)
    have hprev (i : ℕ) (hi : i ≤ m) :
        level (1+η) b i ≤ S + 2/δ * (D (m+1+1) - D J + ε * (((m+1:ℕ):ℝ) + 1 - J)) := by
      have := ih i hi
      push_cast
      linarith
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · by_cases hf : Fast η b (m+1)
      · have h2 := mul_le_mul_of_nonneg_left (fast (m+1) (by omega) hf) hA.le
        have h3 : 2/δ * δ = 2 := by field_simp
        have h4 := level_succ (κ := 1+η) hb hm m
        have h5 := ih m le_rfl
        have h6 := mul_nonneg hA.le hε
        push_cast
        linarith
      · unfold Fast at hf
        push Not at hf
        obtain ⟨i,hi',hl⟩ := hf
        have : i ≠ m+1 := by
          rintro rfl
          exact lt_irrefl _ hl
        exact hl.le.trans (hprev i (by omega))
    · exact hprev i (by omega)

/-- Merging of the four one-scale statements. -/
theorem loss_linear (hb : ∀ j, 0 < b j) (hm : Antitone b) (hδ : 0 < δ) (hη : 0 < η)
    (hη' : η < 1/10) (hk : 1 ≤ k)
    (drift : ∀ ε > 0, ∀ᶠ j in atTop, -ε ≤ D (j+1) - D j) (step : ∃ K, ∀ j, D (j+1) - D j ≤ K)
    (fast : ∀ j ≥ j₀, Fast η b j → δ ≤ D (j+1) - D j)
    (grow : ∀ j ≥ j₀, Wide b j → D (j+1) - D j < δ →
      level (1+η) b j + η*k/2 ≤ level (1+η) b (j+k))
    (jump : ∃ c > 0, ∀ r ≥ j₀, ∀ j ≥ r, Wide b r → D (j+1) - D j < δ →
      c * (4:ℝ)^(-((j:ℝ) - r + D j - D r)) * b r ≤ b j)
    (wide : ∀ n, ∃ j ≥ n, Wide b j) :
    ∃ ε > 0, ∃ C, ∀ n : ℕ, ε * n - C ≤ D n := by
  obtain ⟨c,hc,jump⟩ := jump
  obtain ⟨K,step⟩ := step
  have h0 : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  obtain ⟨C₁,hC⟩ : ∃ C₁, C₁ = |Real.logb 2 c| / 2 + 5/4 := ⟨_,rfl⟩
  have hC1 : 0 < C₁ := by rw [hC]; positivity
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = δ / (C₁+δ) * min δ (1/4) / 2 := ⟨_,rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  let ε := min (min 1 θ) (min (η*θ/8) (η*δ/16))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεθ : ε ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : 2/θ * ε ≤ η/4 := by
    have h1 : ε ≤ η*θ/8 := (min_le_right _ _).trans (min_le_left _ _)
    calc 2/θ * ε ≤ 2/θ * (η*θ/8) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η/4 := by field_simp; norm_num
  have hεδ : 2/δ * ε ≤ η/8 := by
    have h1 : ε ≤ η*δ/16 := (min_le_right _ _).trans (min_le_right _ _)
    calc 2/δ * ε ≤ 2/δ * (η*δ/16) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η/8 := by field_simp; norm_num
  obtain ⟨J₁,hJ₁⟩ := eventually_atTop.mp (drift ε hε)
  obtain ⟨J,hJ,hwJ⟩ := wide (max j₀ J₁)
  have hJ0 : j₀ ≤ J := (le_max_left _ _).trans hJ
  replace drift (j : ℕ) (hj : J ≤ j) : -ε ≤ D (j+1) - D j :=
    hJ₁ j (((le_max_right _ _).trans hJ).trans hj)
  let Q (r : ℕ) : Prop := J ≤ r ∧ Wide b r ∧
    η/4 * ((r:ℝ) - J) ≤ 2/θ * (D r - D J) + (level (1+η) b r - level (1+η) b J)
  have hQJ : Q J := ⟨le_rfl,hwJ,by simp⟩
  obtain ⟨i,hi,hS⟩ := Finset.exists_max_image (Finset.range (J+1)) (level (1+η) b) ⟨J,by simp⟩
  have hS' (i' : ℕ) (hi' : i' ≤ J) : level (1+η) b i' ≤ level (1+η) b i :=
    hS i' (Finset.mem_range.mpr (by omega))
  have hA : 0 < 2/θ + 2/δ := by positivity
  let e := min (min δ (1/4)) (η/8 / (2/θ + 2/δ))
  have he : 0 < e := by positivity
  let E := (level (1+η) b i - level (1+η) b J + 2/δ*|K| + η/8) / (2/θ + 2/δ)
  have main (n : ℕ) (hn : J ≤ n) : e * ((n:ℝ) - J) - (E + (C₁ + 2*k)) ≤ D n - D J := by
    classical
    let r := Nat.findGreatest Q n
    obtain ⟨hr1,hr2,hr3⟩ : Q r := Nat.findGreatest_spec hn hQJ
    have hrn : r ≤ n := Nat.findGreatest_le n
    obtain ⟨s,hs,hws,hs1,hs2⟩ := advance hb hδ hη hη' hk hc hr2 hC hθ hε.le hε1 hεθ hεη
      (fun j hj => drift j (hr1.trans hj)) (fun j hj => jump r (hJ0.trans hr1) j hj hr2)
      (grow r (hJ0.trans hr1) hr2) wide
    have hsn : n < s := by
      by_contra hle
      exact Nat.findGreatest_is_greatest hs (not_lt.mp hle) ⟨hr1.trans hs.le,hws,by linarith⟩
    have h1 := hs2 n hrn hsn
    have h2 := fast_count hb hm hδ hη' hS' drift hε.le (fun j hj => fast j (hJ0.trans hj)) hr1 r le_rfl
    have hrJ : (0:ℝ) ≤ (r:ℝ) - J := sub_nonneg.mpr (Nat.cast_le.mpr hr1)
    have hnr : (0:ℝ) ≤ (n:ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr hrn)
    have h3 : η/8 * ((r:ℝ) - J) - (level (1+η) b i - level (1+η) b J + 2/δ*|K| + η/8) ≤
        (2/θ + 2/δ) * (D r - D J) := by
      have h4 := mul_le_mul_of_nonneg_left ((step r).trans (le_abs_self K)) (by positivity : 0 ≤ 2/δ)
      have h5 := mul_le_mul_of_nonneg_right hεδ (by linarith : (0:ℝ) ≤ (r:ℝ) + 1 - J)
      linarith
    have h6 : η/8 / (2/θ + 2/δ) * ((r:ℝ) - J) - E ≤ D r - D J := by
      have : η/8 / (2/θ + 2/δ) * ((r:ℝ) - J) - E =
          (η/8 * ((r:ℝ) - J) - (level (1+η) b i - level (1+η) b J + 2/δ*|K| + η/8)) /
            (2/θ + 2/δ) := by
        simp only [E]
        ring
      rw [this, div_le_iff₀' hA]
      exact h3
    have h7 := mul_le_mul_of_nonneg_right (min_le_left (min δ (1/4)) (η/8 / (2/θ + 2/δ))) hnr
    have h8 := mul_le_mul_of_nonneg_right (min_le_right (min δ (1/4)) (η/8 / (2/θ + 2/δ))) hrJ
    simp only [e]
    linarith
  obtain ⟨p,-,hp⟩ := Finset.exists_max_image (Finset.range (J+1)) (fun n => |D n|) ⟨J,by simp⟩
  refine ⟨e,he,|D p| + e*J + |E + (C₁ + 2*k)|,fun n => ?_⟩
  have hDJ := neg_abs_le (D J)
  have h9 := hp J (by simp)
  have h10 := le_abs_self (E + (C₁ + 2*k))
  rcases le_or_gt J n with hn | hn
  · have := main n hn
    linarith
  · have h11 := hp n (Finset.mem_range.mpr (by omega))
    have h12 := neg_abs_le (D n)
    have h13 : e * (n:ℝ) ≤ e * J := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) he.le
    have h14 := abs_nonneg (E + (C₁ + 2*k))
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge
end
