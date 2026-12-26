module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Loose
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Hoelder

/-! A null direction squared is a pure symmetric tensor. Its sampled window and all its
moments are bounded in the same units as the planar double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner)

variable {R L n : ℕ} {f : Fin N → ℝ}

def nullPaint (i : Fin N) (f : Fin N → ℝ) (w : Space → ℝ) : Chain.Paint N :=
  .tensor (Matrix.of fun a b => null i f a * null i f b) w

theorem nullPaint_pure (hf : ∑ a ∈ univ.erase i, f a ^ 2 = 1) (w : Space → ℝ) :
    (nullPaint i f w).Pure := by
  have h1 : skew i f f = 0 := by
    rw [skew, sub_eq_zero, ← hf]
    exact sum_congr rfl fun a _ => sq _
  refine ⟨Matrix.ext fun _ _ => mul_comm _ _, ?_⟩
  change null i f ⬝ᵥ null i f = (0 : ℂ)
  rw [null_dot, h1, Complex.ofReal_zero]

theorem null_norm (hf : ∑ a ∈ univ.erase i, f a ^ 2 = 1) (a : Fin N) : ‖null i f a‖ ≤ 1 := by
  by_cases ha : a = i
  · simp [null, ha]
  have h1 := single_le_sum (f := fun k => f k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_erase.mpr ⟨ha, mem_univ _⟩ : a ∈ univ.erase i)
  simpa [null, ha] using (sq_le_one_iff_abs_le_one _).mp (h1.trans_eq hf)

theorem nullPaint_small (hf : ∑ a ∈ univ.erase i, f a ^ 2 = 1) {w : Space → ℝ}
    (hw : ∀ p, |w p| ≤ 3) : (nullPaint i f w).Small 3 := by
  refine ⟨fun a b => ?_, hw⟩
  change ‖null i f a * null i f b‖ ≤ 3
  rw [norm_mul]
  exact (mul_le_mul (null_norm hf _) (null_norm hf _) (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem nullPaint_spin (i : Fin N) (f : Fin N → ℝ) (w : Space → ℝ) (x : Site)
    (σ : SpinConfiguration N) :
    (nullPaint i f w).spin (σ x) = look (null i f) x σ ^ 2 := by
  simp only [nullPaint, Chain.Paint.spin, Matrix.of_apply, look, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The normalized sum with a weight on sites. -/
def doubleWindow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin N → ℝ) (w : Site → ℝ) (σ : SpinConfiguration N) : ℂ :=
  (∑ x ∈ box (L * R), ((w x / (R : ℝ) ^ 3 : ℝ) : ℂ) * look (null i f) x σ ^ 2) /
    (double i j ν R : ℂ)

theorem continuous_doubleWindow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin N → ℝ) (w : Site → ℝ) : Continuous (doubleWindow i j ν L R f w) :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_look _ _).pow 2)).div_const _

theorem doubleWindow_eq (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L : ℕ) (hR : 1 ≤ R) (f : Fin N → ℝ) (w : Site → ℝ) :
    doubleWindow i j ν L R f w =
      (nullPaint i f (w ∘ corner R)).value i j ν L R := by
  funext σ
  rw [Chain.Paint.value, Chain.sample_sum _ fun _ => by simp]
  simp only [nullPaint_spin, doubleWindow]
  change _ = (∑ x ∈ box (L * R), ((w (corner R (Tensor.point R x)) / (R : ℝ) ^ 3 : ℝ) : ℂ) *
    look (null i f) x σ ^ 2) / (double i j ν R : ℂ)
  simp only [Chain.corner_point hR]

theorem doubleWindow_moment (h : Chain.Moment i j ν) (L n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin N → ℝ) (w : Site → ℝ),
      (∑ a ∈ univ.erase i, f a ^ 2 = 1) → (∀ x, |w x| ≤ 3) →
      ∫ σ, ‖doubleWindow i j ν L R f w σ‖ ^ n ∂ν.toMeasure ≤ C := by
  obtain ⟨C, R₀, hC⟩ := h L n 3
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R h1 h2 f w hf hw
  rw [doubleWindow_eq i j ν L h2]
  exact (hC R h1 _ (nullPaint_pure hf _) (nullPaint_small hf fun _ => hw _)).trans (le_abs_self _)

theorem prod_sq_le {s : Finset (Fin n)} (w : Fin n → ℂ) :
    ‖∏ l ∈ s, w l‖ ^ 2 ≤ 1 + ∑ l ∈ s, ‖w l‖ ^ (2 * n) := by
  rw [norm_prod, ← prod_pow]
  have h0 : 0 ≤ ∑ l ∈ s, ‖w l‖ ^ (2 * n) := sum_nonneg fun _ _ => by positivity
  by_cases h : ∀ l ∈ s, ‖w l‖ ^ 2 ≤ 1
  · exact (prod_le_one₀ (fun _ _ => sq_nonneg _) h).trans (le_add_of_nonneg_right h0)
  push Not at h
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun a => ‖w a‖ ^ 2) ⟨l, hl⟩
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) hmax).trans ?_
  rw [prod_const]
  have h1 := pow_le_pow_right₀ (h.le.trans (hmax l hl)) (s.card_le_univ.trans_eq (Fintype.card_fin n))
  rw [← pow_mul (‖w m‖) 2 n] at h1
  exact h1.trans ((single_le_sum (f := fun k => ‖w k‖ ^ (2 * n)) (fun _ _ => by positivity) hm).trans
    (le_add_of_nonneg_left zero_le_one))

theorem doubleWindow_product (h : Chain.Moment i j ν) (L n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ) (w : Fin n → Site → ℝ)
      (s : Finset (Fin n)), (∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1) →
      (∀ l x, |w l x| ≤ 3) →
      ∫ σ, ‖∏ l ∈ s, doubleWindow i j ν L R (f l) (w l) σ‖ ^ 2 ∂ν.toMeasure ≤ C := by
  obtain ⟨C, hc, hC⟩ := doubleWindow_moment h L (2 * n)
  refine ⟨1 + n * C, by positivity, ?_⟩
  filter_upwards [hC] with R hR f w s hf hw
  let G (l : Fin n) := doubleWindow i j ν L R (f l) (w l)
  have hG (l) : Continuous (G l) := continuous_doubleWindow _ _ _ _ _ _ _
  have hi (l) : Integrable (fun σ => ‖G l σ‖ ^ (2 * n)) ν.toMeasure :=
    ((hG l).norm.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' := integrable_finsetSum s fun l _ => hi l
  refine (integral_mono
    (((continuous_finsetProd s fun l _ => hG l).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((integrable_const 1).add hi') (fun σ => prod_sq_le (s := s) (fun l => G l σ))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi', integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun l _ => hi l]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ C fun l _ => hR _ _ (hf l) (hw l)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin n)) hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
