module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One actual step with an independent chart at its right endpoint.
The rate remaining after the two integrations and the change of chart
can be chosen to be one eighth of the cutoff rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Filter Real Set

variable {x y C D z e : ℝ} {f : ℝ → ℝ}

theorem controlled_mono (h : Controlled C x f) (hle : C ≤ D) : Controlled D x f := by
  obtain ⟨a, b, he⟩ := h
  refine ⟨a, b, he.measurable, he.deep, he.constant.trans hle, he.linear.trans hle, ?_, ?_⟩
  · intro s hs
    exact (he.small _ hs).trans (mul_le_mul_of_nonneg_right hle
      (rpow_nonneg ((exp_pos _).le.trans hs.1) _))
  · intro s hs
    exact (he.large _ hs).trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hs.1))

theorem raw_mono (h : Raw C x z e f) (hz : 0 ≤ z) (he : 0 ≤ e) (hle : C ≤ D) :
    Raw D x z e f := by
  obtain ⟨a, b, ha, hb, hs⟩ := h.small
  refine ⟨h.measurable, ⟨a, b, ha.trans hle, hb.trans hle, ?_⟩, ?_⟩
  · intro s hmem
    exact (hs s hmem).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (mul_nonneg hz (rpow_nonneg ((exp_pos _).le.trans hmem.1) _)) he))
  · intro s hmem
    exact (h.large s hmem).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (mul_nonneg hz (rpow_nonneg (zero_le_one.trans hmem.1) _)) he))

def total (w : Cutoff) (C : ℝ) : ℝ := C + seamCost w C + price w C

theorem total_ge (w : Cutoff) (hC : 0 ≤ C) : C ≤ total w C :=
  (le_add_of_nonneg_right (seamCost_nonneg w hC)).trans (le_add_of_nonneg_right (price_nonneg w hC))

/-- Compare the two endpoints using just their pointwise agreement on
the common interval of half the original logarithmic depth. -/
theorem Equation.visit {H V P Q F : ℝ → ℝ → ℝ} (h : Equation x C H V P Q F)
    (w : Cutoff) (hx : 4 ≤ exp (x / 2)) (hy : x / 2 ≤ y)
    (hend : Controlled C x (H 1)) (hnext : Controlled C y f)
    (hc : ContinuousOn f (band y))
    (he : ∀ s ∈ band (x / 2), |H 1 s - f s| ≤ C * exp (-x)) :
    |-w.reading y f - -w.reading x (H 0) - w.average x F| ≤
      total w C * exp (-(x / 8)) := by
  have h₀ := one_le_exp_iff.mp (by linarith only [h.deep] : 1 ≤ exp x)
  have hm := seam w h.constant hx (half_le_self h₀) hy hend hnext
    (h.profile.section_curvature ⟨zero_le_one, le_rfl⟩) hc
    (by simpa only [show 2 * (x / 2) = x by ring] using he)
  rw [show x / 2 / 4 = x / 8 by ring, sub_eq_neg_add] at hm
  refine (h.step w rfl hm).trans ?_
  have hn := mul_nonneg h.constant (exp_pos (-(x / 8))).le
  have hp := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [h₀] : -(x / 4) ≤ -(x / 8))) (price_nonneg w h.constant)
  unfold total
  linarith only [hn, hp]

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ γ : ℝ} {E : Correction Y F O m b t₀}

/-- Late and deep visits automatically fit both transition intervals. -/
theorem late (E : Correction Y F O m b t₀) (hγ : 0 < γ) :
    ∃ N : ℝ, ∀ u : Sample, Sample.Valid E u → N ≤ u.depth →
      2 ≤ atStep E u ∧ 4 ≤ exp (γ * atStep E u / 2) := by
  have ht : Tendsto (fun t : ℝ => min (t ^ (E.β + E.β)) t) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(tendsto_rpow_atTop (add_pos E.power E.power)).eventually_ge_atTop a,
      eventually_ge_atTop a] with t hp hl using le_min hp hl
  have he := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop (half_pos hγ))
  obtain ⟨N, hn⟩ := eventually_atTop.mp (((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually_ge_atTop 2)).and (he.eventually_ge_atTop 4))
  refine ⟨N, fun u hu hN => ?_⟩
  obtain ⟨⟨hn₀, hn₂⟩, hn₄⟩ := hn u.depth hN
  have hle : min (u.depth ^ (E.β + E.β)) u.depth ≤ atStep E u := by
    apply min_le_min (Real.rpow_le_rpow hn₀ hu.depth_le (add_pos E.power E.power).le)
    exact (min_le_right _ _).trans (min_le_min le_rfl
      (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _))
  refine ⟨hn₂.trans hle, hn₄.trans (exp_le_exp.mpr ?_)⟩
  dsimp only [Function.comp_apply]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hγ.le) two_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
