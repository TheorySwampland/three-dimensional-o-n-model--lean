module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Pair
import Mathlib.MeasureTheory.Integral.Prod

/-! The moving window eventually stays in a fixed compact set.
On the product of this set and the fixed support the power has a
positive lower bound off the null diagonal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation Metric

theorem lower {μ : FieldLaw 2} {Δ : ℝ} (hu : UnitCovariance μ Δ)
    (hd : 0 < Δ) (_hd' : Δ < 3/2) {x : Point 2} {f : ℕ → RealTest} (hf : Concentrates f x)
    {g : RealTest} (hg : Window g) (hne : g ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (moment μ [f n] [g]).re := by
  have hm : 0 < ∫ y, g y := by
    have hv : ¬ ∀ y, g y = 0 := fun he => hne (SchwartzMap.ext he)
    obtain ⟨y,hy⟩ := not_forall.mp hv
    exact integral_pos_of_integrable_nonneg_ne_zero g.continuous g.integrable hg.2 hy
  have hk : IsCompact (closedBall x 1 ×ˢ tsupport ⇑g) :=
    (isCompact_closedBall _ _).prod hg.1
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (radius_continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
  let C := (max 1 B) ^ (-2 * Δ)
  have hC : 0 < C := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨C * ∫ y, g y, mul_pos hC hm, ?_⟩
  filter_upwards [hf.eventually_near zero_lt_one] with n hn
  rw [moment_singleton, (hu (f n) g).2, Complex.ofReal_re]
  calc
    _ = ∫ p : Point 2 × Point 2, C * (f n p.1 * g p.2) := by
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, (hf.1 n).2.2, one_mul]
    _ ≤ _ := by
      refine integral_mono_ae (((f n).integrable.mul_prod g.integrable).const_mul C)
        (hu (f n) g).1 (Collision.ae_ne.mono fun p hp => ?_)
      by_cases hp₁ : f n p.1 = 0
      · simp [hp₁]
      by_cases hp₂ : g p.2 = 0
      · simp [hp₂]
      have hb : radius (p.1 - p.2) ≤ max 1 B := by
        have hh : ‖radius (p.1 - p.2)‖ ≤ B :=
          hB p ⟨ball_subset_closedBall (hn _ hp₁), subset_tsupport _ hp₂⟩
        exact (le_abs_self _).trans (hh.trans (le_max_right _ _))
      dsimp only
      rw [mul_assoc (powerKernel _ _ _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
        (radius_pos (sub_ne_zero.mpr hp)) hb (by linarith only [hd]))
        (mul_nonneg ((hf.1 n).2.1 _) (hg.2 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
