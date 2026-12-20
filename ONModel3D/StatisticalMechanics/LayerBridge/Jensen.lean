module

public import ONModel3D.StatisticalMechanics.Prism.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The one-step Jensen bound for the middle segment in
ising-ii/lateral.md, lines 68–74. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X]

theorem log_integral_ge (ρ : Measure X) [IsProbabilityMeasure ρ] (p f : C(X, ℝ))
    (hp : ∀ x, 0 < p x) (hf : ∀ x, 0 < f x) (hi : (∫ x, p x ∂ρ) = 1) :
    (∫ x, p x * (Real.log (f x) - Real.log (p x)) ∂ρ) ≤ Real.log (∫ x, f x ∂ρ) := by
  have ip := p.continuous.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have iF := f.continuous.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  let Z := ∫ x, f x ∂ρ
  have hZ : 0 < Z := by
    unfold Z
    rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) iF,
      Set.eq_univ_of_forall (s := Function.support (⇑f)) (fun x => (hf x).ne'), measure_univ]
    exact zero_lt_one
  have hc := p.continuous.mul ((f.continuous.log (fun x => (hf x).ne')).sub
    (p.continuous.log (fun x => (hp x).ne')))
  calc
    _ ≤ ∫ x, f x / Z + p x * (Real.log Z - 1) ∂ρ := by
      refine integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((iF.div_const Z).add (ip.mul_const _)) (fun x => ?_)
      have h := Real.log_le_sub_one_of_pos (div_pos (div_pos (hf x) hZ) (hp x))
      rw [Real.log_div (div_pos (hf x) hZ).ne' (hp x).ne', Real.log_div (hf x).ne' hZ.ne',
        le_sub_iff_add_le, le_div_iff₀ (hp x)] at h
      linarith only [h]
    _ = _ := by
      rw [integral_add (iF.div_const Z) (ip.mul_const _), integral_div, integral_mul_const, hi,
        div_self hZ.ne', one_mul, add_sub_cancel]

variable [SecondCountableTopology X] [T2Space X]

theorem log_evolve_ge (A : Prism.Transfer X) (Q : C(X × X, ℝ))
    (hq : ∀ z, 0 < Q z) (hi : ∀ x, (∫ y, Q (x, y) ∂A.ρ) = 1)
    (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (x : X) :
    (∫ y, Q (x, y) * (Real.log (A.T x y) - Real.log (Q (x, y)) + Real.log (f y)) ∂A.ρ) ≤
      Real.log (A.evolve f x) := by
  let p : C(X, ℝ) := ⟨fun y => Q (x, y), Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine le_trans (le_of_eq ?_) (log_integral_ge A.ρ p (A.T x * f)
    (fun y => hq (x, y)) (fun y => mul_pos (A.T_pos x y) (hf y)) (hi x))
  apply integral_congr_ae
  filter_upwards with y
  rw [ContinuousMap.mul_apply, Real.log_mul (A.T_pos x y).ne' (hf y).ne', sub_add_eq_add_sub]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
