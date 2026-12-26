module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Removal
import Mathlib.Tactic

/-! Refinement from the Gaussian record to the exact outer projections.
The three fields are required to agree only after taking Gaussian averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

variable [Fintype T]

open Chance (source both selected)
variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  [IsProbabilityMeasure ν]

variable {b g e : (T → Bool) → Ω → ℝ}

theorem Refines.target_eq (hg : Refines ν Y G g) (he : Refines ν Y D e)
    (hY : Continuous Y) (hG : Continuous G) (hD : Continuous D) (t L : ℝ)
    (ω : T → Bool) (x : selected ω → ℝ) :
    mix (selected ω) ν Y (target t L G D) x =
      mix (selected ω) ν Y (target t L (g ω) (e ω)) x := by
  rw [mix_target _ hY hG hD, mix_target _ hY (hg.cont ω) (he.cont ω), hg.agree, he.agree]

theorem Input.refine_le (a : Input ν Y h B G D d)
    (hb : Refines ν Y B b) (hg : Refines ν Y G g) (he : Refines ν Y D e)
    (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool) :
    (∫ x, J t (mix (selected ω) ν Y B x) (mix (selected ω) ν Y (target t L G D) x)) ≤
      ∫ σ, J t (b ω σ) (target t L (g ω) (e ω) σ) ∂ν := by
  have h₁ := continuous_target (hg.cont ω) (he.cont ω) t L
  have h₂ := target_nonneg ht hL (hg.pos ω) (he.pos ω)
  have hi := compact_integrable (ν := ν) (continuous_J ht (hb.cont ω) h₁ (hb.pos ω) h₂)
  simp only [hb.agree,hg.target_eq he a.signal a.contG a.contD]
  exact integral_J_mix_le _ a.signal.measurable ht (compact_integrable (hb.cont ω))
    (compact_integrable h₁) (hb.pos ω) h₂ hi

variable [DecidableEq T]

theorem Input.main_le (a : Input ν Y h B G D d)
    (hb : Refines ν Y B b) (hg : Refines ν Y G g) (he : Refines ν Y D e)
    (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool)
    (hs : selected ω ⊆ R) (hc : (R \ selected ω).card ≤ 2)
    (i j : R) (hi : (i:T) ∉ selected ω) (hj : (j:T) ∉ selected ω) :
    (∫ x, integrand R ν Y t B (target t L G D) i j x) ≤
      factor * ∫ σ, J t (b ω σ) (target t L (g ω) (e ω) σ) ∂ν := by
  have hc' := continuous_target a.contG a.contD t L
  exact (remove hs hc a.signal.measurable a.unit ht (compact_integrable a.contB)
    a.posB (compact_integrable hc') (target_nonneg ht hL a.posG a.posD) i j hi hj).trans
      (mul_le_mul_of_nonneg_left (a.refine_le hb hg he ht hL ω) factor_pos.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
