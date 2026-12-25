module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Exponential

/-! Exponential moments of linear functions of the amplitudes of a slab, from the quadratic form
of the covariances and from its row sums. See non-gaussianity/positive/coarse.md, the
exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S : Finset Site} {M : ℝ}

theorem link_signal_nonneg (h : Setting β ν i j) (x y : ↥S) :
    0 ≤ link ν.toMeasure (signal i j S x) (signal i j S y) := by
  have h1 := correlated_signal h S x y ∅ (fun _ _ => 1) (fun _ => continuous_const)
    fun _ _ _ => one_pos
  simp only [Finset.prod_empty, one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  exact sub_nonneg.mpr h1

/-- The quadratic form of the covariances. -/
def form (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) (S : Finset Site)
    (v : ↥S → ℝ) : ℝ := ∑ x, ∑ y, v x * v y * link ν.toMeasure (signal i j S x) (signal i j S y)

/-- The form is bounded by the row sums on the support. -/
theorem form_le (h : Setting β ν i j) {v : ↥S → ℝ}
    (hM : ∀ x, v x ≠ 0 → ∑ y with v y ≠ 0, link ν.toMeasure (signal i j S x) (signal i j S y) ≤ M) :
    form ν i j S v ≤ M * ∑ x, v x ^ 2 := by
  classical
  let L (x y : ↥S) : ℝ := link ν.toMeasure (signal i j S x) (signal i j S y)
  have hL (x y : ↥S) : 0 ≤ L x y := link_signal_nonneg h x y
  have hs (x y : ↥S) : L x y = L y x := by simp only [L, link, mul_comm]
  let T := univ.filter fun x => v x ≠ 0
  have h1 : form ν i j S v ≤ ∑ x ∈ T, ∑ y ∈ T, (v x ^ 2 * L x y / 2 + v y ^ 2 * L y x / 2) := by
    have h2 : form ν i j S v = ∑ x ∈ T, ∑ y ∈ T, v x * v y * L x y := by
      rw [form, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : v x = 0
      · simp [hx]
      · rw [ite_eq_left hx, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : v y = 0
        · simp [hy]
        · rw [ite_eq_left hy]
    rw [h2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← hs x y]
    nlinarith [mul_nonneg (sq_nonneg (v x - v y)) (hL x y)]
  refine h1.trans ?_
  have h3 : ∑ x ∈ T, ∑ y ∈ T, v x ^ 2 * L x y / 2 ≤ M / 2 * ∑ x, v x ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x => M / 2 * v x ^ 2) (Finset.subset_univ T) fun x _ hx => ?_)
    · rw [← Finset.sum_div, ← Finset.mul_sum]
      have h4 := mul_le_mul_of_nonneg_left (hM x (mem_filter.mp hx).2) (sq_nonneg (v x))
      change v x ^ 2 * ∑ y ∈ T, L x y ≤ _ at h4
      linarith
    · have : v x = 0 := by simpa [T] using hx
      simp [this]
  have h5 : ∑ x ∈ T, ∑ y ∈ T, v y ^ 2 * L y x / 2 = ∑ x ∈ T, ∑ y ∈ T, v x ^ 2 * L x y / 2 :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  rw [h5]
  linarith

/-- The exponential moment for nonnegative coefficients. -/
theorem exp_positive (h : Setting β ν i j) {v : ↥S → ℝ} (hv : ∀ x, 0 ≤ v x) (hM : 0 < M)
    (hF : form ν i j S v ≤ M) :
    ∫ σ, Real.exp (|∑ x, v x * signal i j S x σ| / (16 * √(6 * M))) ∂ν.toMeasure ≤ 4 := by
  classical
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  let v' (x : Site) : ℝ := if hx : x ∈ S then v ⟨x, hx⟩ else 0
  have hv' (x : ↥S) : v' x = v x := dite_eq_left x.2
  have h1 (σ : SpinConfiguration N) : ∑ x, v x * signal i j S x σ = Source.ampSum S v' i j σ := by
    rw [Source.ampSum, ← Finset.sum_coe_sort S fun x => v' x * amp i j x σ]
    exact Finset.sum_congr rfl fun x _ => by rw [hv']; rfl
  have h2 : form ν i j S v = Source.ampForm ν S v' i j := by
    rw [Source.ampForm, form, ← Finset.sum_coe_sort S fun x => ∑ y ∈ S, v' x * v' y *
      link ν.toMeasure (amp i j x) (amp i j y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort S fun y => v' x * v' y * link ν.toMeasure (amp i j x) (amp i j y)]
    exact Finset.sum_congr rfl fun y _ => by rw [hv', hv']; rfl
  have h3 : ∫ σ, Source.gapSquare S v' i j σ ∂ν.toMeasure ≤ 6 * M := by
    rw [Source.gap_mean h, ← h2]
    have h4 : 2 * (N:ℝ) / (N - 2) ≤ 6 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h5 : 0 ≤ 2 * (N:ℝ) / (N - 2) := div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left hF h5).trans (mul_le_mul_of_nonneg_right h4 hM.le)
  have h6 := Source.exp_abs_le h S (v := v') (fun x => by
    simp only [v']
    split_ifs
    · exact hv _
    · exact le_rfl) (by positivity) h3
  simpa only [h1, div_eq_inv_mul, one_div, mul_one] using h6

/-- The exponential moment for arbitrary coefficients. -/
theorem exp_signed (h : Setting β ν i j) {v : ↥S → ℝ} (hM : 0 < M)
    (hF : form ν i j S (fun x => |v x|) ≤ M) :
    ∫ σ, Real.exp (|∑ x, v x * signal i j S x σ| / (32 * √(6 * M))) ∂ν.toMeasure ≤ 4 := by
  have hq := signal_bounded h S
  have ts (w : ↥S → ℝ) : Tame fun σ => ∑ x, w x * signal i j S x σ := tame_sum _ fun x _ =>
    (tame_const _).mul ⟨hq.measurable x, 1, hq.bounded x⟩
  have mono (w : ↥S → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ |v x|) : form ν i j S w ≤ M :=
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (mul_le_mul (hw' x) (hw' y) (hw y) (abs_nonneg _)) (link_signal_nonneg h x y)).trans hF
  have h1 := exp_positive h (v := fun x => max (v x) 0) (fun x => le_max_right _ _) hM
    (mono _ (fun x => le_max_right _ _) fun x => max_le (le_abs_self _) (abs_nonneg _))
  have h2 := exp_positive h (v := fun x => max (-v x) 0) (fun x => le_max_right _ _) hM
    (mono _ (fun x => le_max_right _ _) fun x => max_le (neg_le_abs _) (abs_nonneg _))
  set s := 16 * √(6 * M) with hs
  have hs0 : 0 < s := by positivity
  have i1 := (tame_exp_abs (ts fun x => max (v x) 0) s).integrable (μ := ν.toMeasure)
  have i2 := (tame_exp_abs (ts fun x => max (-v x) 0) s).integrable (μ := ν.toMeasure)
  have h3 : ∫ σ, Real.exp (|∑ x, v x * signal i j S x σ| / (32 * √(6 * M))) ∂ν.toMeasure ≤
      ∫ σ, (Real.exp (|∑ x, max (v x) 0 * signal i j S x σ| / s) / 2 +
        Real.exp (|∑ x, max (-v x) 0 * signal i j S x σ| / s) / 2) ∂ν.toMeasure := by
    refine integral_mono (tame_exp_abs (ts v) _).integrable
      ((i1.div_const 2).add (i2.div_const 2)) fun σ => ?_
    dsimp only
    set a := |∑ x, max (v x) 0 * signal i j S x σ|
    set b := |∑ x, max (-v x) 0 * signal i j S x σ|
    have h4 : |∑ x, v x * signal i j S x σ| ≤ a + b := by
      refine le_trans (le_of_eq ?_) (abs_sub _ _)
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases le_total (v x) 0 with h5 | h5
      · rw [max_eq_right h5, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h5, max_eq_right (by linarith)]
        ring
    have h5 : |∑ x, v x * signal i j S x σ| / (32 * √(6 * M)) ≤ (a / s + b / s) / 2 := by
      rw [← add_div, div_div, show s * 2 = 32 * √(6 * M) by rw [hs]; ring]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    have h6 : Real.exp ((a / s + b / s) / 2) ≤ Real.exp (a / s) / 2 + Real.exp (b / s) / 2 := by
      have h7 := sq_nonneg (Real.exp (a / s / 2) - Real.exp (b / s / 2))
      have h8 (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [sub_sq, h8, h8, mul_assoc, ← Real.exp_add, ← add_div] at h7
      linarith
    exact (Real.exp_le_exp.mpr h5).trans h6
  refine h3.trans ?_
  rw [integral_add (i1.div_const 2) (i2.div_const 2), integral_div, integral_div]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
