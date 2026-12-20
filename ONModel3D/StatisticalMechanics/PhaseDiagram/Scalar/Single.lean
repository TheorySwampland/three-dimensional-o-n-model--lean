module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Switch
import Mathlib.MeasureTheory.Integral.Prod

/-! Difference of the two single-colour bond probabilities,
continuity/scalar-phase/finite.md, lines 35–45. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory

theorem single_gap {β : ℝ} (hb : 0 < β) (e : LatticeBond) :
    (law hb).real (pin e (1,0)) - (law hb).real (pin e (0,1)) =
      β * (readings (plus β) (bondValue 1 e) - readings (free β) (bondValue 1 e)) := by
  have ht : traceEdges ∅ ⁻¹' {∅} = Set.univ := by ext; simp [traceEdges]
  have hp (a : Flag) : (law hb).real (pin e a) = ∫ w, entry β e a w ∂stage β := by
    simpa only [law, ht, Set.univ_inter, source_self, one_mul, background,
      Finset.prod_empty, mul_one] using
      mass_trace_pin hb 0 0 (Finset.notMem_empty e) (Finset.empty_subset _) a
  have hi (a : Flag) : Integrable (entry β e a) (stage β) :=
    (((factor β e a.1).continuous.comp continuous_fst).mul
      ((factor β e a.2).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hf : Integrable (fun w : Double => bondValue 1 e w.1) (stage β) :=
    ((bondValue 1 e).continuous.comp continuous_fst).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hg : Integrable (fun w : Double => bondValue 1 e w.2) (stage β) :=
    ((bondValue 1 e).continuous.comp continuous_snd).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hp, hp, ← integral_sub (hi _) (hi _)]
  calc
    _ = ∫ w : Double, β * (bondValue 1 e w.1 - bondValue 1 e w.2) ∂stage β :=
      integral_congr_ae (ae_of_all _ fun w => singleton_exchange β e w.1 w.2)
    _ = _ := by
      rw [integral_const_mul, integral_sub hf hg, stage, integral_fun_fst, integral_fun_snd,
        probReal_univ, probReal_univ, one_smul, one_smul]
      rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
