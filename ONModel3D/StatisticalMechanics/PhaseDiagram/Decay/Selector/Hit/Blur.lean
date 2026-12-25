module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Form
import Mathlib.Tactic

/-! The average of a window over a density has at most the energy of the window, and its
potential is the average of the potentials, plateau/hit.md, (1), the lower half of the
capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space)
open Chain (newton)
open scoped Convolution Topology Pointwise

variable {f ρ : Space → ℝ}

theorem newton_translate (f : Space → ℝ) (a x : Space) :
    newton (fun z => f (z - a)) x = newton f (x - a) := by
  rw [newton_shift, newton_shift]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [sub_right_comm])

theorem pair_translate (f : Space → ℝ) (a : Space) :
    pair (fun z => f (z - a)) (fun z => f (z - a)) = pair f f := by
  simp only [pair, newton_translate]
  exact integral_sub_right_eq_self (fun x => f x * newton f x) a

/-- The average of a window over a density. -/
def blur (ρ f : Space → ℝ) : Space → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

theorem blur_apply (ρ f : Space → ℝ) (x : Space) : blur ρ f x = ∫ a, ρ a * f (x - a) := rfl

theorem contDiff_blur {n : ℕ} (hρ : Continuous ρ) (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f) :
    ContDiff ℝ n (blur ρ f) := hfc.contDiff_convolution_right _ hρ.locallyIntegrable hf

theorem compact_blur (hρc : HasCompactSupport ρ) (hfc : HasCompactSupport f) :
    HasCompactSupport (blur ρ f) := hρc.convolution _ hfc

/-- The average has at most the energy of the window. -/
theorem pair_blur_le (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (h1 : ∫ x, ρ x = 1) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    pair (blur ρ f) (blur ρ f) ≤ pair f f := by
  set k := blur ρ f with hk
  have ck : ContDiff ℝ 2 k := contDiff_blur (n := 2) hρ hf hfc
  have kc : HasCompactSupport k := compact_blur hρc hfc
  have cW := continuous_newton ck.continuous kc
  have cF : Continuous (Function.uncurry fun x a => ρ a * f (x - a) * newton k x) := by
    have h2 : Continuous fun p : Space × Space => ρ p.2 * f (p.1 - p.2) * newton k p.1 :=
      ((hρ.comp continuous_snd).mul (hf.continuous.comp (continuous_fst.sub continuous_snd))).mul
        (cW.comp continuous_fst)
    exact h2
  have hF : HasCompactSupport (Function.uncurry fun x a => ρ a * f (x - a) * newton k x) := by
    refine .of_support_subset_isCompact
      ((hfc.isCompact.add hρc.isCompact).prod hρc.isCompact) fun p hp => ?_
    have h2 : ρ p.2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have h3 : f (p.1 - p.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    exact ⟨⟨p.1 - p.2, subset_closure h3, p.2, subset_closure h2, sub_add_cancel _ _⟩,
      subset_closure h2⟩
  have h2 := integral_integral_swap (cF.integrable_of_hasCompactSupport hF
    (μ := (volume : Measure Space).prod volume))
  have e1 : pair k k = ∫ x, ∫ a, ρ a * f (x - a) * newton k x :=
    integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)
  have e2 (a : Space) : ∫ x, ρ a * f (x - a) * newton k x = ρ a * pair (fun x => f (x - a)) k := by
    rw [pair, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)
  have hfa (a : Space) : HasCompactSupport fun x => f (x - a) :=
    hfc.comp_homeomorph (Homeomorph.subRight a)
  have e3 (a : Space) : ρ a * pair (fun x => f (x - a)) k ≤ ρ a * ((pair f f + pair k k) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (h0 a)
    rw [← pair_translate f a]
    exact pair_le (hf.comp (contDiff_id.sub contDiff_const)) (hfa a) ck kc
  have hiρ := hρ.integrable_of_hasCompactSupport (μ := (volume : Measure Space)) hρc
  have h3 : pair k k ≤ (pair f f + pair k k) / 2 := by
    calc pair k k = ∫ a, ρ a * pair (fun x => f (x - a)) k := by
          rw [e1, h2]
          exact integral_congr_ae (ae_of_all _ e2)
      _ ≤ ∫ a, ρ a * ((pair f f + pair k k) / 2) := by
          refine integral_mono ?_ (hiρ.mul_const _) e3
          have h4 := (cF.integrable_of_hasCompactSupport hF
            (μ := (volume : Measure Space).prod volume)).integral_prod_right
          exact h4.congr (ae_of_all _ e2)
      _ = _ := by rw [integral_mul_const, h1, one_mul]
  linarith

/-- The potential of an average. -/
theorem newton_blur (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : Space) :
    newton (blur ρ f) x = ∫ a, f a * newton ρ (x - a) := by
  have hk := locallyIntegrable_inv
  have hkn : LocallyIntegrable fun w : Space => ‖‖w‖⁻¹‖ := by
    simpa only [norm_inv, norm_norm] using hk
  have h1 := convolution_assoc (L := ContinuousLinearMap.mul ℝ ℝ) (L₂ := ContinuousLinearMap.mul ℝ ℝ)
    (L₃ := ContinuousLinearMap.mul ℝ ℝ) (L₄ := ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure Space)) (ν := (volume : Measure Space)) (f := fun w : Space => ‖w‖⁻¹)
    (g := ρ) (k := f) (x₀ := x) (fun a b c => mul_assoc a b c)
    hk.aestronglyMeasurable hρ.aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun y => hρc.convolutionExists_right _ hk hρ y)
    (ae_of_all _ fun y => hfc.norm.convolutionExists_right _ hρ.norm.locallyIntegrable hf.norm y)
    ((hρc.norm.convolution _ hfc.norm).convolutionExists_right _ hkn
      (hfc.norm.continuous_convolution_right _ hρ.norm.locallyIntegrable hf.norm) x)
  rw [newton_convolution (blur ρ f)]
  refine h1.symm.trans ?_
  rw [← newton_convolution, convolution_def, ← integral_sub_left_eq_self _ volume x]
  exact integral_congr_ae (ae_of_all _ fun a => by
    simp only [sub_sub_cancel, ContinuousLinearMap.mul_apply', mul_comm])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
