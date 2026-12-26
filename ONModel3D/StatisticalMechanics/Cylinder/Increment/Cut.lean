module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Series
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Bounded polynomial cutoffs on the squared sine of the time frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

theorem polynomial_cut {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ q : Polynomial ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ q.eval x ∧ q.eval x ≤ 1 ∧
      (x ≤ δ → q.eval x ≤ η) ∧ (2*δ ≤ x → 1-q.eval x ≤ η) := by
  let f (x : ℝ) := min 1 (max 0 ((x-δ)/δ))
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (η/2) (half_pos hη)
  refine ⟨(p+Polynomial.C (η/2))*Polynomial.C (1+η)⁻¹, fun x hx => ?_⟩
  have h := abs_lt.mp (hp x hx)
  have hf₀ : 0 ≤ f x := le_min zero_le_one (le_max_left _ _)
  have hf₁ : f x ≤ 1 := min_le_left _ _
  have hu : 0 < 1+η := by positivity
  have hp₀ : 0 ≤ p.eval x + η/2 := by linarith only [h.1,hf₀]
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_C,
    ← div_eq_mul_inv]
  refine ⟨div_nonneg hp₀ hu.le, (div_le_iff₀ hu).mpr ?_, fun hx' => ?_, fun hx' => ?_⟩
  · linarith only [h.2,hf₁]
  · have he : f x = 0 := by
      unfold f
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hδ.le),
        min_eq_right zero_le_one]
    rw [div_le_iff₀ hu]
    linarith only [h.2,he,sq_nonneg η]
  · have he : f x = 1 := by
      apply min_eq_left
      exact le_max_of_le_right ((le_div_iff₀ hδ).mpr (by linarith only [hx']))
    rw [sub_le_comm,le_div_iff₀ hu]
    linarith only [h.1,he,sq_nonneg η]

theorem series_cut {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ a, ∀ t : ℝ, 0 ≤ wave a t ∧ wave a t ≤ 1 ∧
      (Real.sin t^2 ≤ δ → wave a t ≤ η) ∧ (2*δ ≤ Real.sin t^2 → 1-wave a t ≤ η) := by
  obtain ⟨q,hq⟩ := polynomial_cut hδ hη
  obtain ⟨b,hb⟩ := sin_sq_series
  obtain ⟨a,ha⟩ := polynomial_series q b
  refine ⟨a, fun t => ?_⟩
  rw [ha,hb]
  exact hq _ ⟨sq_nonneg _, Real.sin_sq_le_one t⟩

theorem approximate (hm : 0 < m) (he : Even m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, 0 < v → ∃ a : ℕ →₀ ℝ, ∀ t : ℝ,
      0 ≤ wave a t ∧ wave a t ≤ wave (test m) t ∧
      wave (test m) t ≤ wave a t + ε * wave (diff 1) t ∧
      |wave a t| ≤ 8 ∧ (Real.sin t ^2 ≤ δ → |wave a t| ≤ v) := by
  obtain ⟨B,hB,hb⟩ := slow_le_sin_sq he
  let δ := ε/(2*B)
  refine ⟨δ,by unfold δ; positivity,fun v hv => ?_⟩
  let η := min (v/8) (ε/B)
  obtain ⟨b,h⟩ := series_cut (show 0 < δ by unfold δ; positivity)
    (show 0 < η by unfold η; positivity)
  refine ⟨seriesMul (test m) b, fun t => ?_⟩
  obtain ⟨h₀,h₁,hl,hr⟩ := h t
  have hp := wave_test_nonneg m t
  have hu : wave (test m) t ≤ 8 := (wave_test_le m t).trans
    (div_le_self (by norm_num) (by exact_mod_cast hm))
  have hg : wave (test m) t * wave b t ≤ wave (test m) t := mul_le_of_le_one_right hp h₁
  rw [wave_seriesMul,abs_of_nonneg (mul_nonneg hp h₀)]
  refine ⟨mul_nonneg hp h₀,hg,?_,hg.trans hu,fun ht => ?_⟩
  · have hx : slow m t * (1-wave b t) ≤ ε := by
      rcases le_total (Real.sin t ^2) (2*δ) with hs|hs
      · refine le_trans (mul_le_of_le_one_right (slow_nonneg _ _) (by linarith only [h₀]))
          ((hb t).trans ((mul_le_mul_of_nonneg_left hs hB.le).trans ?_))
        unfold δ
        exact le_of_eq (by field_simp)
      · have hq : slow m t ≤ B := (hb t).trans (mul_le_of_le_one_right hB.le (Real.sin_sq_le_one _))
        exact (mul_le_mul hq ((hr hs).trans (min_le_right _ _)) (sub_nonneg.mpr h₁) hB.le).trans_eq
          (mul_div_cancel₀ _ hB.ne')
    rw [test_factor, wave_diff, Nat.cast_one, one_mul]
    linarith only [mul_le_mul_of_nonneg_left hx (jump_nonneg t)]
  · exact (mul_le_mul hu ((hl ht).trans (min_le_left _ _)) h₀ (by norm_num)).trans_eq
      (mul_div_cancel₀ _ (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
