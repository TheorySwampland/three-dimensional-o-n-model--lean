module

public import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Precision
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Connected
import Mathlib.Tactic

/-! Uniform longitudinal susceptibility on a field window chosen after
the spectral exponent. Both quantities use the same prism and field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)

variable {N : ℕ+} {β ρ m δ a : ℝ} {r : ℕ} [NeZero r]

theorem Estimate.of_power (hN : 2 ≤ N.val) (hρ : 0 < ρ) (hm : 0 < m)
    (hδ : 0 < δ) (ha : δ < a/16) (ha' : a ≤ 1/2)
    (hp : Power N β ρ m r δ a) (hc : Connected N β ρ m r δ) :
    Estimate N β ρ m r (lower δ) (upper δ) := by
  intro ε he
  obtain ⟨K,hK,hk⟩ := curvature_envelope N (NeZero.pos r) hδ
  let q := min (m^2/2) (ε * (m^2/2) / (1 + m^2 + K))
  have hq : 0 < q := by unfold q; positivity
  have hl : (1 + m^2 + K)*q / (m^2/2) ≤ ε := by
    rw [div_le_iff₀ (by positivity),← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  filter_upwards [hc q hq,hp.approx hδ ha ha' hq,
    hp.precise hN hρ hm (by linarith only [ha,hδ]) hq,
    (Excess.upper_far hδ).eventually_ge_atTop 1] with L h₀ h₁ h₂ h₃ t ht
  exact (normalize_error hm h₃ (hk L t ht.1) (h₀ t ht) (h₁ t ht) (h₂ t ht)
    (min_le_left _ _)).trans hl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
