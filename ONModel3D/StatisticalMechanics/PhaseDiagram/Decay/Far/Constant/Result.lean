module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Main
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input

/-! The second charge is almost constant between the ends of a still interval, for three or
more components. The double label of an inner scale under two far legs reads the second charge
at the outer scale. Its smoothed square does not see the outer scale on a still interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Ratio (wave relative relative_pos cross Steady Smooth near_tendsto)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The smooth reading of the second charge at one scale, plateau/drift.md (3). -/
def Reading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ V : ℝ, 0 < V ∧ Tendsto (fun a => cross i j ν a a / relative i j ν a) atTop (𝓝 V)

theorem reading_of_smooth (hs : Smooth i j ν) : Reading i j ν := by
  obtain ⟨v, hv, -, h⟩ := hs
  exact ⟨v ^ 2, by positivity, by simpa using h 0⟩

/-- The arithmetic of the comparison of two relative values. -/
theorem ratio_close {V τ x y X Y : ℝ} (hV : 0 < V) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 20)
    (hy : 1 / 2 ≤ y) (h1 : |X - V * x| ≤ V * τ * x) (h2 : |Y - V * y| ≤ V * τ * y)
    (h3 : |X - Y| ≤ V * τ) : |x / y - 1| ≤ 20 * τ := by
  have hy0 : 0 < y := by linarith
  have h4 : V * |x - y| ≤ V * (τ * (1 + x + y)) := by
    rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV]
    have e : V * (x - y) = -(X - V * x) + (X - Y) + (Y - V * y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add_left
      (abs_neg _).le _)) le_rfl).trans ?_)
    linarith
  have h5 := le_of_mul_le_mul_left h4 hV
  have h6 : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  have h7 : 0 ≤ |x - y| := abs_nonneg _
  nlinarith

theorem constant (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Replace i j ν) (hs : Reading i j ν) (hu : Steady i j ν) :
    Combine.Constant i j ν := by
  intro δ hδ
  obtain ⟨V, hV, hs⟩ := hs
  obtain ⟨C, hC, hsine⟩ := sine_compare hN h hij hq
  obtain ⟨K, hK, n₀, hmain⟩ := main_term (by omega) h hij hq
  let τ : ℝ := min δ 1 / 20
  have hτ : 0 < τ := by have := lt_min hδ one_pos; positivity
  have hτ1 : τ ≤ 1 / 20 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hτδ : 20 * τ ≤ δ := by
    have : 20 * τ = min δ 1 := by simp only [τ]; ring
    rw [this]; exact min_le_left _ _
  let g : ℝ := V * τ / (8 * (C + 1))
  have hg : 0 < g := by positivity
  have hCg : 6 * C * g ≤ V * τ * (3 / 4) := by
    have e : 6 * C * g = V * τ * (3 / 4) * (C / (C + 1)) := by simp only [g]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  -- the width, the strength of the sine and the distance of the scales
  obtain ⟨w, hw, hr⟩ := hr (g ^ 2) (by positivity)
  have hgap := hr w le_rfl
  let W : ℝ := 1536000000 * (w:ℝ) ^ 3
  have hW : 0 < W := by have : (0:ℝ) < w := by exact_mod_cast hw
                        positivity
  let t : ℝ := min (1 / 2) (min g (1 / (4 * W)))
  have ht : 0 < t := lt_min (by norm_num) (lt_min hg (by positivity))
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have htg : t ≤ g := (min_le_right _ _).trans (min_le_left _ _)
  have htw : t * W ≤ 1 / 4 := by
    have h1 : t ≤ 1 / (4 * W) := (min_le_right _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right h1 hW.le).trans (le_of_eq (by field_simp))
  obtain ⟨M, a₀, hsine⟩ := hsine (g * t) (by positivity)
  obtain ⟨q₁, hq₁⟩ := exists_pow_lt_of_lt_one (show 0 < V * τ / 2 / (K + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hKq : K * (1 / 2) ^ q₁ ≤ V * τ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity)).mp hq₁
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) q₁]
  set q := 11 + M + q₁ with hqdef
  obtain ⟨κ, hκ, hset⟩ := soft_settled h hij (q := q) hw (by omega) ht ht2 htw
    (show 0 < V * τ / 4 by positivity)
  -- the late scales
  have hread : ∀ᶠ b : ℕ in atTop, |cross i j ν b b / relative i j ν b - V| < V * τ / 2 := by
    have := (hs.sub_const V).abs
    rw [sub_self, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨b₀, hread⟩ := eventually_atTop.mp hread
  have hsteady := (near_tendsto (relative_pos h hij) hu q).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hwide : ∀ᶠ a : ℕ in atTop, w ≤ 2 ^ a :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop w)
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((hgap.and hsteady).and hwide)
  refine ⟨κ, hκ, 0, A + a₀ + n₀ + b₀ + q, fun m hm n hn hstill => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, m = a + q := ⟨m - q, by omega⟩
  rw [add_zero] at hn
  obtain ⟨⟨hgap, hsteady⟩, hwide⟩ := hA a (by omega)
  set u := relative i j ν a
  have hu0 : 0 < u := relative_pos h hij a
  let X (b : ℕ) : ℝ := ∫ σ, hard i j a u σ * far i j (wave b) (wave b) σ ∂ν.toMeasure
  have hX (b : ℕ) (hb : a + q ≤ b) :
      |X b - V * (relative i j ν b / u)| ≤ V * τ * (relative i j ν b / u) := by
    have hb0 := relative_pos h hij b
    have h1 := hmain b (by omega) a (by omega) u hu0
    have h2 : (2:ℝ) ^ a / 2 ^ b ≤ (1 / 2) ^ q₁ := by
      rw [div_le_iff₀ (by positivity), one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity),
        ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 < relative i j ν b / u := div_pos hb0 hu0
    have h4 := h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h2 hK).trans hKq) h3.le)
    have h5 : |cross i j ν b b / u - V * (relative i j ν b / u)| ≤
        V * τ / 2 * (relative i j ν b / u) := by
      have e : cross i j ν b b / u - V * (relative i j ν b / u) =
          (cross i j ν b b / relative i j ν b - V) * (relative i j ν b / u) := by field_simp
      rw [e, abs_mul, abs_of_pos h3]
      exact mul_le_mul_of_nonneg_right (hread b (by omega)).le h3.le
    have h6 := (abs_sub_le (X b) (cross i j ν b b / u) (V * (relative i j ν b / u))).trans
      (add_le_add h4 h5)
    linarith
  have hgap2 : ∫ σ, ‖gap2 i j a w u σ‖ ^ 2 ∂ν.toMeasure ≤ g ^ 2 / 4 ^ a := by
    simpa only [gap2, leaf_window] using hgap
  have hS (b : ℕ) (hb : a + q ≤ b) := hsine a (by omega) b (by omega) w (g ^ 2) t (by positivity) ht hgap2
  have hsum : t ^ 2 + √(g ^ 2) + g * t / t ≤ 3 * g := by
    rw [Real.sqrt_sq hg.le, mul_div_cancel_right₀ _ ht.ne']
    nlinarith
  have hdiff : |X n - X (a + q)| ≤ V * τ := by
    set r := t * 2 ^ a with hrdef
    have hr0 : 0 < r := by positivity
    have ch := continuous_hard (i := i) (j := j) (N := N) a u
    have cs := continuous_soft (i := i) (j := j) (N := N) a w
    let G (σ : SpinConfiguration N) : ℝ := r * hard i j a u σ - Real.sin (r * soft i j a w σ)
    have cG : Continuous G := (continuous_const.mul ch).sub
      (Real.continuous_sin.comp (continuous_const.mul cs))
    have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
      hF.integrable_of_hasCompactSupport (.of_compactSpace _)
    have iG (b : ℕ) : Integrable (fun σ => G σ * far i j (wave b) (wave b) σ) ν.toMeasure :=
      hi (cG.mul (continuous_far' (i := i) (j := j) (wave b) (wave b)))
    have iH (b : ℕ) : Integrable (fun σ => hard i j a u σ * far i j (wave b) (wave b) σ)
        ν.toMeasure := hi (ch.mul (continuous_far' (i := i) (j := j) (wave b) (wave b)))
    have e : r * (X n - X (a + q)) = ∫ σ, G σ * far i j (wave n) (wave n) σ ∂ν.toMeasure -
        ∫ σ, G σ * far i j (wave (a + q)) (wave (a + q)) σ ∂ν.toMeasure +
          ∫ σ, Real.sin (r * soft i j a w σ) * (far i j (wave n) (wave n) σ -
            far i j (wave (a + q)) (wave (a + q)) σ) ∂ν.toMeasure := by
      have i3 : Integrable (fun σ => Real.sin (r * soft i j a w σ) * (far i j (wave n) (wave n) σ -
          far i j (wave (a + q)) (wave (a + q)) σ)) ν.toMeasure :=
        hi ((Real.continuous_sin.comp (continuous_const.mul cs)).mul
          ((continuous_far' (i := i) (j := j) (wave n) (wave n)).sub
            (continuous_far' (i := i) (j := j) (wave (a + q)) (wave (a + q)))))
      have i4 : Integrable (fun σ => G σ * far i j (wave n) (wave n) σ -
          G σ * far i j (wave (a + q)) (wave (a + q)) σ) ν.toMeasure := (iG n).sub (iG (a + q))
      rw [← integral_sub (iG n) (iG (a + q)), ← integral_add i4 i3]
      simp only [X]
      rw [← integral_sub (iH n) (iH (a + q)), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [G]; ring
    have h1 := (hS n hn).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h2 := (hS (a + q) le_rfl).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h3 := hset a n hwide hn hstill
    have h4 : r * |X n - X (a + q)| ≤ r * (V * τ) := by
      rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0, e]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_)
      have h5 := mul_le_mul_of_nonneg_left hCg hr0.le
      linarith
    exact le_of_mul_le_mul_left h4 hr0
  have hfin := ratio_close hV hτ hτ1 hsteady.le (hX n hn)
    (hX (a + q) le_rfl) hdiff
  rw [div_div_div_cancel_right₀ hu0.ne'] at hfin
  exact hfin.trans hτδ

/-- The statement for the outputs of the module `Selector`. -/
theorem constant_of_selected (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν) : Combine.Constant i j ν :=
  constant hN h hij hq hs.replace (reading_of_smooth hs.smooth) hs.steady

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
