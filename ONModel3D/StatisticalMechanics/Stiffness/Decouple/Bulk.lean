module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Size
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All moments of the kernel pairing of two macroscopic sources, uniformly in the
scale and in the sources. The pairing is a spatial average of the marked potential
and a short range part with a stretched exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Source bulk)
open Mark (Axes)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Finset Site} {f g : Site → ℝ} {L R : ℕ}

theorem moments (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : Compact.Moments β E ν := by
  obtain ⟨t, h0, h⟩ := Walk.exists_potentialBounds hβ hν ha
  exact (h t h0 le_rfl).2.moments

/-- The conditional covariance of two signs has small norms at large distance. -/
theorem exists_covariance_sized (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) {m : ℕ}
    (hm : 1 ≤ m) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x y : Site,
      Sized ν.toMeasure m (fun σ => covariance β 0 (amplitude E.p σ) x y)
        (C * Frozen.stretched c (y - x)) := by
  obtain ⟨C, c, hc, h⟩ := (Span.hasDecay hβ hν ha).1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨|C| ^ (1 / m : ℝ), c / m, by positivity, by positivity, fun x y => ?_⟩
  let F (σ : SpinConfiguration N) := covariance β 0 (amplitude E.p σ) x y
  have hF : Measurable F := Span.measurable_covariance hβ.le E.p x y
  have h0 (σ) : 0 ≤ F σ := Span.covariance_nonneg hβ.le E.p σ x y
  have h1 (σ) : F σ ≤ 1 := Color.covariance_le_one hβ.le le_rfl (Local.amplitude_nonneg E.p σ) x y
  have hb (k : ℕ) (σ) : ‖|F σ| ^ k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), abs_of_nonneg (h0 σ)]
    exact pow_le_one₀ (h0 σ) (h1 σ)
  have hi (k : ℕ) : Integrable (fun σ => |F σ| ^ k) ν.toMeasure :=
    Integrable.of_bound (hF.abs.pow_const k).aestronglyMeasurable 1 (.of_forall (hb k))
  have h2 : ∫ σ, F σ ∂ν.toMeasure ≤ |C| * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
    have h3 := h x y
    rw [integral_shade E ν hF.aestronglyMeasurable] at h3
    simp only [F, amplitude_p_cover] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  refine sized_of_moment hm hF.aestronglyMeasurable (hi m)
    (mul_nonneg (by positivity) (Frozen.stretched_nonneg _ _)) ?_
  calc ∫ σ, |F σ| ^ m ∂ν.toMeasure ≤ ∫ σ, F σ ∂ν.toMeasure := by
        refine integral_mono (hi m) (by simpa [abs_of_nonneg (h0 _)] using hi 1) fun σ => ?_
        dsimp only
        rw [abs_of_nonneg (h0 σ)]
        exact pow_le_of_le_one (h0 σ) (h1 σ) (Nat.one_le_iff_ne_zero.mp hm)
    _ ≤ |C| * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := h2
    _ = _ := by
        rw [mul_pow, Frozen.stretched_dist, ← Real.rpow_natCast (|C| ^ _), ← Real.rpow_mul
          (abs_nonneg _), one_div_mul_cancel hm0.ne', Real.rpow_one, ← Real.exp_natCast_mul]
        congr 2
        field_simp

/-- The pairing is at most a spatial average of the potential and of the covariances. -/
theorem abs_pairing_le (hβ : 0 < β) (hf : Source L R P f) (hg : Source L R Q g) (hR : 1 ≤ R)
    (σ : SpinConfiguration N) : |pairing β E R P Q f g σ| ≤
      ∑ x ∈ P, ((R:ℝ) ^ 3)⁻¹ * |bulk β E R Q g x σ| +
        ∑ x ∈ P, ∑ y ∈ Q, ((R:ℝ) ^ 5)⁻¹ * covariance β 0 (amplitude E.p σ) x y := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let a := amplitude E.p σ
  have ha0 := Local.amplitude_nonneg E.p σ
  have ha1 (x : Site) : a x ≤ 1 := Local.amplitude_le_one E.norm_p σ x
  let U (x : Site) := height β 0 a x * bulk β E R Q g x σ
  let S (x y : Site) := f x * (g y * (a x * a y * covariance β 0 a x y))
  have e1 : pairing β E R P Q f g σ =
      ∑ x ∈ P, ((R:ℝ) ^ 3)⁻¹ * (f x * U x) + ∑ x ∈ P, ∑ y ∈ Q, ((R:ℝ) ^ 5)⁻¹ * S x y := by
    rw [pairing, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := height_mul_potential hβ.le le_rfl ha0 hR0.ne' Q g x
    have h1 : U x = (∑ y ∈ Q, excess β 0 a x y * g y) / (R:ℝ) ^ 2 := by
      rw [← h]
      simp only [U, bulk, a]
      field_simp
    rw [h1, ← Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [S, excess, a]
    field_simp
    ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((R:ℝ) ^ 3)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [U]
    rw [abs_mul, abs_mul, abs_of_nonneg (height_nonneg hβ.le le_rfl ha0 x)]
    have h1 : height β 0 a x ≤ 1 := height_le_one β 0 (Local.axisP E) σ x
    exact (mul_le_of_le_one_left (mul_nonneg (height_nonneg hβ.le le_rfl ha0 x) (abs_nonneg _))
      (hf.bound x)).trans (mul_le_of_le_one_left (abs_nonneg _) h1)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
    have hc := Span.covariance_nonneg hβ.le E.p σ x y
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((R:ℝ) ^ 5)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [S]
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (ha0 x) (ha0 y)) hc)]
    have h1 : a x * a y * covariance β 0 a x y ≤ covariance β 0 a x y :=
      mul_le_of_le_one_left hc ((mul_le_of_le_one_left (ha0 y) (ha1 x)).trans (ha1 y))
    have h2 : 0 ≤ a x * a y * covariance β 0 a x y := mul_nonneg (mul_nonneg (ha0 x) (ha0 y)) hc
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) h2) (hf.bound x)).trans
      ((mul_le_of_le_one_left h2 (hg.bound y)).trans h1)

theorem measurable_pairing (hβ : 0 < β) (R : ℕ) (P Q : Finset Site) (f g : Site → ℝ) :
    Measurable (pairing β E R P Q f g) :=
  (measurable_couple hβ.le (Local.axisP E) P Q f g).div_const _

/-- All moments of the pairing, uniformly in the scale and in the sources. -/
theorem exists_pairing_moment (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (L : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ P Q f g, Source L R P f → Source L R Q g →
      ∫ σ, |pairing β E R P Q f g σ| ^ m ∂ν.toMeasure ≤ C := by
  have hm1 : (1:ℝ≥0∞) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨C₁, h1⟩ := moments hβ hν ha L m
  obtain ⟨C₂, c, hC₂, hc, h2⟩ := exists_covariance_sized hβ hν ha hm
  let D := |C₁| ^ (1 / m : ℝ)
  let S := ∑' z, Frozen.stretched c z
  have hS0 : 0 ≤ S := tsum_nonneg (Frozen.stretched_nonneg c)
  let K := (2 * (L:ℝ) + 1) ^ 3 * (D + C₂ * S)
  have hD : 0 ≤ D := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨K ^ m, by positivity, fun R hR P Q f g hf hg => ?_⟩
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hU (x : Site) : Sized ν.toMeasure m (fun σ => |bulk β E R Q g x σ|) D := by
    obtain ⟨a1, a2, a3⟩ := h1 R hR Q g hg x
    refine (sized_of_moment hm a1 a2 hD (a3.trans ?_)).of_abs_le' a1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hm0.ne',
      Real.rpow_one]
    exact le_abs_self _
  have h3 := (Sized.sum hm1 P fun x _ => (hU x).const_mul ((R:ℝ) ^ 3)⁻¹).add hm1
    (Sized.sum hm1 P fun x _ => Sized.sum hm1 Q fun y _ => (h2 x y).const_mul ((R:ℝ) ^ 5)⁻¹)
  have h4 := h3.of_abs_le (measurable_pairing hβ R P Q f g).aestronglyMeasurable
    (abs_pairing_le hβ hf hg hR)
  refine ((h4.mono (b := K) ?_).moment hm).2
  have hcard : (P.card : ℝ) ≤ (2 * L + 1) ^ 3 * (R:ℝ) ^ 3 :=
    (by exact_mod_cast Finset.card_le_card hf.inside : (P.card : ℝ) ≤ (box (L * R)).card).trans
      (card_box_le hR L)
  have hsum (x : Site) : ∑ y ∈ Q, Frozen.stretched c (y - x) ≤ S := by
    have h : Summable fun y => Frozen.stretched c (y - x) :=
      (Equiv.subRight x).summable_iff.mpr (Frozen.summable_stretched hc)
    exact (h.sum_le_tsum Q fun y _ => Frozen.stretched_nonneg _ _).trans_eq
      ((Equiv.subRight x).tsum_eq (Frozen.stretched c))
  have h5 : ∑ x ∈ P, |((R:ℝ) ^ 3)⁻¹| * D ≤ (2 * L + 1) ^ 3 * D := by
    rw [Finset.sum_const, nsmul_eq_mul, abs_of_pos (by positivity)]
    calc (P.card : ℝ) * (((R:ℝ) ^ 3)⁻¹ * D) ≤ (2 * L + 1) ^ 3 * (R:ℝ) ^ 3 * (((R:ℝ) ^ 3)⁻¹ * D) := by
          gcongr
      _ = _ := by field_simp
  have h6 : ∑ x ∈ P, ∑ y ∈ Q, |((R:ℝ) ^ 5)⁻¹| * (C₂ * Frozen.stretched c (y - x)) ≤
      (2 * L + 1) ^ 3 * (C₂ * S) := by
    have h7 : ((R:ℝ) ^ 5)⁻¹ ≤ ((R:ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hR0 (by norm_num))
    calc _ ≤ ∑ x ∈ P, ((R:ℝ) ^ 3)⁻¹ * (C₂ * S) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, abs_of_pos (by positivity)]
          exact mul_le_mul h7 (mul_le_mul_of_nonneg_left (hsum x) hC₂) (mul_nonneg hC₂
            (Finset.sum_nonneg fun y _ => Frozen.stretched_nonneg _ _)) (by positivity)
      _ = (P.card : ℝ) * (((R:ℝ) ^ 3)⁻¹ * (C₂ * S)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L + 1) ^ 3 * (R:ℝ) ^ 3 * (((R:ℝ) ^ 3)⁻¹ * (C₂ * S)) := by gcongr
      _ = _ := by field_simp
  exact (add_le_add h5 h6).trans_eq (by simp only [K]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
