module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Composition
public import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Tactic.Positivity

/-! An arbitrary family of polynomial observations of one analytic
germ has a common geometric rate, even with unbounded degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Strip
open scoped NNReal ENNReal

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem common {o : X} {f : X → Y} (hf : AnalyticAt ℝ f o) :
    ∃ L > (0:ℝ), ∀ g : Y → ℝ, CPolynomialAt ℝ g (f o) →
      ∃ B > (0:ℝ), Geometric (g ∘ f) o L B := by
  obtain ⟨p,A,C,hA,hC,hp,hu⟩ := Strip.series hf
  let D := max 1 C
  have ha : 0 < A := one_pos.trans_le hA
  have hd : 1 ≤ D := le_max_left _ _
  have hh : 0 < D := one_pos.trans_le hd
  have hb (n : ℕ) (_ : n > 0) : ‖p n‖ ≤ D*A^n := (hu n).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨2 * (1*D*A),by positivity,fun g hg => ?_⟩
  obtain ⟨q,n,hq⟩ := hg
  have he := q.radius_eq_top_of_eventually_eq_zero (Filter.eventually_atTop.mpr ⟨n,hq.finite⟩)
  have hr : ((1:ℝ≥0):ℝ≥0∞) < q.radius := by rw [he]; exact ENNReal.coe_lt_top
  obtain ⟨B,hB,hb'⟩ := q.norm_le_div_pow_of_pos_of_lt_radius one_pos hr
  have h (n : ℕ) : ‖q n‖ ≤ B * (1:ℝ)^n := by simpa using hb' n
  exact ⟨B,hB,Strip.of_series (hq.hasFPowerSeriesAt.comp hp)
    (Strip.composed ha.le hd le_rfl hB.le hb h)⟩

variable {A : Type} [Fintype A] {n : ℕ}

theorem multilinear (L : Y [×n]→L[ℝ] Y) (c : Fin n → A)
    (o : (Y →L[ℝ] ℝ) × (A → Y)) :
    CPolynomialAt ℝ (fun p : (Y →L[ℝ] ℝ) × (A → Y) =>
      p.1 (L (fun i => p.2 (c i)))) o := by
  let T := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => Y) Y ℝ).flip L
  let J : (A → Y) →L[ℝ] Fin n → Y :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (c i)
  let H := (ContinuousLinearMap.fst ℝ (Y →L[ℝ] ℝ) (A → Y)).prod
    (J.comp (ContinuousLinearMap.snd ℝ (Y →L[ℝ] ℝ) (A → Y)))
  exact T.cpolynomialAt_uncurry_of_multilinear.comp (H.cpolynomialAt o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
