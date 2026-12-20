module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Variational
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Jensen and cross-entropy bounds for positive densities in
os/vector/surface.md, lines 12–40, equation (2). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory PhaseDiagram

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]

theorem log_ratio_le {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, 0 < F x) (hg : ∀ x, 0 < G x) {E : ℝ}
    (h : (∫ x, F x / G x ∂ρ) ≤ Real.exp E) :
    (∫ x, Real.log (F x) ∂ρ) ≤ (∫ x, Real.log (G x) ∂ρ) + E := by
  have hf' := hF.log fun x => (hf x).ne'
  have hg' := hG.log fun x => (hg x).ne'
  have hc : Continuous (fun x => Real.log (F x) - Real.log (G x)) := hf'.sub hg'
  rw [add_comm, ← sub_le_iff_le_add, ← integral_sub
    (hf'.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg'.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (Quenched.integral_le_logTilt ρ hc).trans ?_
  apply (Real.log_le_iff_le_exp (integral_exp_pos
    (hc.rexp.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)))).mpr
  simpa only [Real.exp_sub, Real.exp_log (hf _), Real.exp_log (hg _)] using h

theorem cross_entropy_le {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ x, 0 < q x)
    (hi : (∫ x, p x ∂ρ) = 1) (hj : (∫ x, q x ∂ρ) = 1) :
    (∫ x, Real.log (q x) * p x ∂ρ) ≤ ∫ x, Real.log (p x) * p x ∂ρ := by
  have hlp := hp.log fun x => (hp' x).ne'
  have hlq := hq.log fun x => (hq' x).ne'
  rw [← sub_nonneg, ← integral_sub
    ((hlp.fun_mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hlq.fun_mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa only [ContinuousMap.coe_mk, sub_mul] using
    Patch.entropy_nonneg ρ ⟨p,hp⟩ ⟨q,hq⟩ hp' hq' hi hj

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
