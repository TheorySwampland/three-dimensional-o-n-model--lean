module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Past
import Mathlib.Tactic.LinearCombination

/-! The overlap of two predictions from the past is controlled by the overlap of the samples
themselves, by convexity of even powers. See non-gaussianity/positive/prune.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

theorem tangent_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (r : ℕ) :
    a ^ (r+1) + (r+1) * a ^ r * (x - a) ≤ x ^ (r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ (r+1) * a ^ r * (x - a) ^ 2 := by positivity
    push_cast
    rw [pow_succ x (r+1), mul_comm (x ^ (r+1))]
    refine le_trans (le_of_eq ?_) ((sub_le_self _ h2).trans h1)
    ring

/-- The tangent of an even power. -/
theorem tangent (x g : ℝ) (r : ℕ) :
    g ^ (2*(r+1)) + 2 * (r+1) * g ^ (2*r+1) * (x - g) ≤ x ^ (2*(r+1)) := by
  have h1 := tangent_nonneg (sq_nonneg x) (sq_nonneg g) r
  rw [← pow_mul, ← pow_mul, ← pow_mul] at h1
  have h2 : 0 ≤ (r+1) * g ^ (2*r) * (x - g) ^ 2 := by
    have : 0 ≤ g ^ (2*r) := by rw [pow_mul]; positivity
    positivity
  refine le_trans (le_of_eq ?_) ((sub_le_self _ h2).trans h1)
  ring

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I] {K l b : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} {κ : Ω → Measure Ω}
  {ξ : Record K} {e ζ : Record K → Ω → ℝ} {U : I → Ω → ℝ} {c : I → ℝ}

/-- The conditional mass of the screened sample. -/
def share (κ : Ω → Measure Ω) (e : Record K → Ω → ℝ) (ξ : Record K) (ω : Ω) : ℝ :=
  ∫ ω', e ξ ω' ∂κ ω

/-- The conditional mean of the screened sample. -/
def centred (κ : Ω → Measure Ω) (e : Record K → Ω → ℝ) (U : I → Ω → ℝ) (i : I) (ξ : Record K)
    (ω : Ω) : ℝ := (∫ ω', e ξ ω' * U i ω' ∂κ ω) / share κ e ξ ω

omit [Fintype I] in
theorem tame_centred (hP : Past p μ κ) (he : ∀ ξ, Tame (e ξ)) (he' : ∀ ξ ω, 0 ≤ e ξ ω)
    (hU : ∀ i, Tame (U i)) (i : I) (ξ : Record K) : Tame (centred κ e U i ξ) := by
  obtain ⟨B, hB⟩ := (hU i).2
  have hB0 (ω : Ω) : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  refine ⟨((hP.tame ((he ξ).mul (hU i))).1).div (hP.tame (he ξ)).1, B, fun ω => ?_⟩
  have := hP.prob ω
  have h0 : 0 ≤ share κ e ξ ω := integral_nonneg (he' ξ)
  rw [centred, abs_div, abs_of_nonneg h0]
  refine div_le_of_le_mul₀ h0 (hB0 ω) ?_
  refine abs_integral_le_integral_abs.trans ?_
  rw [share, ← integral_const_mul]
  refine integral_mono ((he ξ).mul (hU i)).integrable.abs ((he ξ).integrable.const_mul B)
    fun ω' => ?_
  simp only [abs_mul, abs_of_nonneg (he' ξ ω')]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hB ω') (he' ξ ω')

omit [Fintype I] in
theorem measurable_centred (hP : Past p μ κ) (he : ∀ ξ, Tame (e ξ)) (hU : ∀ i, Tame (U i)) (i : I)
    (ξ : Record K) : Measurable[p] (centred κ e U i ξ) :=
  (hP.measurable _ ((he ξ).mul (hU i))).div (hP.measurable _ (he ξ))

/-- The data of a screened sample `e` and of a test `ζ` which reads the past. -/
structure Test {Ω : Type} (p : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (κ : Ω → Measure Ω)
    (b : ℕ) (e ζ : Record K → Ω → ℝ) : Prop where
  tame : ∀ ξ, Tame (e ξ)
  nonneg : ∀ ξ ω, 0 ≤ e ξ ω
  known : Known b e
  measurable : ∀ ξ, Measurable[p] (ζ ξ)
  indicator : ∀ ξ ω, ζ ξ ω = 0 ∨ ζ ξ ω = 1
  test_known : Known b ζ
  half : ∀ ξ ω, ζ ξ ω = 1 → 1/2 ≤ share κ e ξ ω

theorem Test.tame_test (hP : Past p μ κ) (h : Test p κ b e ζ) (ξ : Record K) : Tame (ζ ξ) :=
  ⟨(h.measurable ξ).mono hP.le le_rfl, 1, fun ω => by
    rcases h.indicator ξ ω with h | h <;> simp [h]⟩

variable [IsProbabilityMeasure μ]

/-- One prediction may be replaced by the sample in the scalar product with a fixed vector. -/
theorem project_le (hq : Signal q) (hP : Past p μ κ) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (ht : Test p κ b e ζ)
    (hU : ∀ i, Tame (U i)) (y : I → ℝ) (r : ℕ) :
    P.cond q μ l (fun ξ ω => ζ ξ ω * (∑ i, y i * (centred κ e U i ξ ω - c i)) ^ (2*(r+1))) ξ ≤
      2 * P.cond q μ l (fun ξ ω => e ξ ω * (∑ i, y i * (U i ω - c i)) ^ (2*(r+1))) ξ := by
  have hq' := hq.regular μ
  let g (ξ : Record K) (ω : Ω) : ℝ := ∑ i, y i * (centred κ e U i ξ ω - c i)
  let X (ω : Ω) : ℝ := ∑ i, y i * (U i ω - c i)
  have hX : Tame X := tame_sum _ fun i _ => (tame_const _).mul (tame_sub_const (hU i) _)
  have hg (ξ : Record K) : Tame (g ξ) := tame_sum _ fun i _ =>
    (tame_const _).mul (tame_sub_const (tame_centred hP ht.tame ht.nonneg hU i ξ) _)
  have hgm (ξ : Record K) : Measurable[p] (g ξ) := by
    refine @Finset.measurable_fun_sum _ _ _ _ _ _ p _ _ fun i _ => ?_
    exact ((measurable_centred hP ht.tame hU i ξ).sub_const _).const_mul _
  have hgk : Known b g := fun ξ ξ' hs => by
    funext ω
    simp only [g, centred, share, ht.known ξ ξ' hs]
  have hζ := ht.tame_test hP
  have he := ht.tame
  have hs (ξ : Record K) : Tame (share κ e ξ) := hP.tame (he ξ)
  -- the test times a power of the prediction reads the past
  have hG (n : ℕ) (ξ : Record K) : Tame fun ω => ζ ξ ω * g ξ ω ^ n :=
    (hζ ξ).mul (tame_pow (hg ξ) n)
  have hGm (n : ℕ) (ξ : Record K) : Measurable[p] fun ω => ζ ξ ω * g ξ ω ^ n :=
    (ht.measurable ξ).mul ((hgm ξ).pow_const n)
  have hGk (n : ℕ) (ω : Ω) : Known b fun ξ => ζ ξ ω * g ξ ω ^ n := fun ξ ξ' hs => by
    simp only [ht.test_known ξ ξ' hs, hgk ξ ξ' hs]
  have h1 := cond_past (l := l) (ξ := ξ) hq hP hlb hb h (hGm (2*(r+1))) (hG (2*(r+1))) he
    (hGk (2*(r+1))) ht.known
  have h2 := cond_past (l := l) (ξ := ξ) (H := fun ξ ω => e ξ ω * X ω) hq hP hlb hb h
    (hGm (2*r+1)) (hG (2*r+1)) (fun ξ => (he ξ).mul hX) (hGk (2*r+1)) fun ξ ξ' hs => by
      simp only [ht.known ξ ξ' hs]
  have h3 : P.cond q μ l (fun ξ ω => ζ ξ ω * g ξ ω ^ (2*r+1) * ∫ ω', e ξ ω' * X ω' ∂κ ω) ξ =
      P.cond q μ l (fun ξ ω => ζ ξ ω * g ξ ω ^ (2*(r+1)) * share κ e ξ ω) ξ := by
    refine P.cond_congr fun ξ' _ ω => ?_
    rcases ht.indicator ξ' ω with h4 | h4
    · simp [h4]
    have := hP.prob ω
    have h5 : share κ e ξ' ω ≠ 0 := by linarith [ht.half ξ' ω h4]
    have h6 : ∫ ω', e ξ' ω' * X ω' ∂κ ω = g ξ' ω * share κ e ξ' ω := by
      have h7 (ω' : Ω) : e ξ' ω' * X ω' =
          ∑ i, y i * (e ξ' ω' * U i ω' - c i * e ξ' ω') := by
        simp only [X, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h8 (i : I) : Integrable (fun ω' => e ξ' ω' * U i ω' - c i * e ξ' ω') (κ ω) :=
        (tame_sub ((he ξ').mul (hU i)) ((tame_const (c i)).mul (he ξ'))).integrable
      simp only [h7]
      rw [integral_finsetSum _ fun i _ => (h8 i).const_mul _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_sub ((he ξ').mul (hU i)).integrable
        ((he ξ').integrable.const_mul _), integral_const_mul, centred, mul_assoc, sub_mul,
        div_mul_cancel₀ _ h5]
      rfl
    rw [h6]
    ring
  rw [h3] at h2
  have h4 : P.cond q μ l (fun ξ ω => ζ ξ ω * g ξ ω ^ (2*(r+1)) * share κ e ξ ω) ξ ≤
      P.cond q μ l (fun ξ ω => e ξ ω * X ω ^ (2*(r+1))) ξ := by
    have h5 : P.cond q μ l (fun ξ ω => (ζ ξ ω * g ξ ω ^ (2*(r+1)) * e ξ ω) +
        (2 * (r+1)) * (ζ ξ ω * g ξ ω ^ (2*r+1) * (e ξ ω * X ω) -
          ζ ξ ω * g ξ ω ^ (2*(r+1)) * e ξ ω)) ξ =
        P.cond q μ l (fun ξ ω => ζ ξ ω * g ξ ω ^ (2*(r+1)) * share κ e ξ ω) ξ := by
      have i1 (ξ : Record K) := ((hG (2*(r+1)) ξ).mul (he ξ)).integrable (μ := μ)
      have i2 (ξ : Record K) := ((hG (2*r+1) ξ).mul ((he ξ).mul hX)).integrable (μ := μ)
      have i3 (ξ : Record K) : Integrable (fun ω => 2 * ((r:ℝ)+1) * (ζ ξ ω * g ξ ω ^ (2*r+1) *
          (e ξ ω * X ω) - ζ ξ ω * g ξ ω ^ (2*(r+1)) * e ξ ω)) μ := ((i2 ξ).sub (i1 ξ)).const_mul _
      rw [P.cond_add hq' i1 i3, P.cond_smul,
        P.cond_sub hq' i2 i1, h2, h1]
      change _ + _ * (_ - P.cond q μ l (fun ξ ω => ζ ξ ω * g ξ ω ^ (2*(r+1)) * share κ e ξ ω) ξ) = _
      rw [sub_self, mul_zero, add_zero]
      rfl
    rw [← h5]
    refine P.cond_mono hq' (fun ξ => ?_) (fun ξ => ((he ξ).mul (tame_pow hX _)).integrable)
      fun ξ' ω => ?_
    · exact (tame_add ((hG _ ξ).mul (he ξ)) ((tame_const _).mul
        (tame_sub ((hG _ ξ).mul ((he ξ).mul hX)) ((hG _ ξ).mul (he ξ))))).integrable
    · have h6 := mul_le_mul_of_nonneg_left (tangent (X ω) (g ξ' ω) r) (ht.nonneg ξ' ω)
      have h7 : 0 ≤ X ω ^ (2*(r+1)) := by rw [pow_mul]; positivity
      rcases ht.indicator ξ' ω with h8 | h8
      · simpa [h8] using mul_nonneg (ht.nonneg ξ' ω) h7
      · rw [h8]
        refine le_trans (le_of_eq ?_) h6
        ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 zero_le_two)
  rw [← P.cond_smul]
  refine P.cond_mono hq' (fun ξ => (hG _ ξ).integrable)
    (fun ξ => (((hG _ ξ).mul (hs ξ)).integrable).const_mul _) fun ξ' ω => ?_
  have h7 : 0 ≤ g ξ' ω ^ (2*(r+1)) := by rw [pow_mul]; positivity
  rcases ht.indicator ξ' ω with h8 | h8
  · simp [h8]
  · have h9 := mul_le_mul_of_nonneg_left (ht.half ξ' ω h8) h7
    rw [h8]
    change 1 * g ξ' ω ^ (2*(r+1)) ≤ _
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
