module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Rank
import Mathlib.Tactic.Positivity

/-! The moving magnetic weight cancels the inverse dilation at every finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset Filter
open Magnetic.Germ (formal specialize)
open Power (shift evaluate_shift)
open scoped Topology Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

variable [CompleteSpace X] {x : (ι → ℝ) → X} {b : (ι → ℝ) → ℝ}

theorem power_weight (hb : AnalyticAt ℝ b 0) (j : ℕ) :
    specialize ψ (formal (fun z => b z ^ j)) = specialize ψ (formal b)^j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact (mul_one _).symm.trans ((constant ψ 1 1).trans (one_smul _ _))
  | succ j ih =>
    simp only [pow_succ]
    rw [Germ.formal_mul (show AnalyticAt ℝ (fun z => b z ^ j) 0 from hb.pow j) hb,
      map_mul,ih]

theorem weight_action (hb : AnalyticAt ℝ b 0) (hx : AnalyticAt ℝ x 0) :
    expand hn ψ (fun z => b z • x z) = shift (specialize ψ (formal b)) (expand hn ψ x) := by
  refine expand_ext fun f => ?_
  rw [evaluate_shift,evaluate_expand hn ψ hx,
    evaluate_expand hn ψ (show AnalyticAt ℝ (fun z => b z • x z) 0 from hb.smul hx)]
  simp only [Function.comp_def,map_smul,smul_eq_mul]
  change specialize ψ (formal (fun z => b z * f (x z))) = specialize ψ (formal b) *
    specialize ψ (formal (fun z => f (x z)))
  rw [Germ.formal_mul hb (show AnalyticAt ℝ (fun z => f (x z)) 0 from (f.analyticAt _).comp hx),
    map_mul]

theorem cancel_weight (hb : AnalyticAt ℝ b 0) (hb₀ : b 0 ≠ 0)
    (hx : AnalyticAt ℝ x 0) (j : ℕ) :
    shift (specialize ψ (formal b)^j) (expand hn ψ (fun z => (b z)⁻¹ ^ j • x z)) =
      expand hn ψ x := by
  have he : specialize ψ (formal b) * specialize ψ (formal (fun z => (b z)⁻¹)) = 1 := by
    rw [← map_mul,← Germ.formal_mul hb (show AnalyticAt ℝ (fun z => (b z)⁻¹) 0 from
      hb.inv hb₀)]
    have hh : (fun z => b z * (b z)⁻¹) =ᶠ[𝓝 0] (fun _ => 1) :=
      (hb.continuousAt.eventually_ne hb₀).mono fun _ h => mul_inv_cancel₀ h
    rw [Germ.congr hh]
    exact (mul_one _).symm.trans ((constant ψ 1 1).trans (one_smul _ _))
  rw [weight_action hn ψ (show AnalyticAt ℝ (fun z => (b z)⁻¹ ^ j) 0 from
    (hb.inv hb₀).pow j) hx,shift_chain,power_weight ψ (show AnalyticAt ℝ
      (fun z => (b z)⁻¹) 0 from hb.inv hb₀),← mul_pow,he,one_pow]
  refine expand_ext fun f => ?_
  rw [evaluate_shift,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
