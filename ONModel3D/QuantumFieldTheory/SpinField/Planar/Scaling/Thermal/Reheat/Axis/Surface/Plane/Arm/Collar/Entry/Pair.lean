module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair

/-! At a fixed temperature, the joint reading on disjoint finite sets
has a continuous density relative to its two marginals. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Pair

open Critical MeasureTheory Filter StatisticalMechanics
open Recovery.Layer (pair pair_fst pair_snd combine combine_read continuous_combine)
open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Finset Site}
    (β : ℝ)

private abbrev f (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  windowDensity 2 A (β,ν)

private theorem density (hν : IsFreeBoundaryState β ν) (h : Disjoint A B) :
    pair ν A B = ((reference 2 A).prod (reference 2 B)).withDensity
      (fun z => ENNReal.ofReal (f β ν (A ∪ B) (combine h z))) := by
  have hm : MeasurePreserving (combine h) ((reference 2 A).prod (reference 2 B))
      (reference 2 (A ∪ B)) := measurePreserving_piFinsetUnion h (fun _ => sphereLaw 2)
  have hh : pair ν A B = (ν.toMeasure.map (read (A ∪ B))).map (combine h).symm := by
    rw [Measure.map_map (combine h).symm.measurable (continuous_read _).measurable]
    refine congrArg (fun g => ν.toMeasure.map g) (funext fun σ => ?_)
    simp only [Function.comp_apply, ← combine_read h, MeasurableEquiv.symm_apply_apply]
  have hd : ν.toMeasure.map (read (A ∪ B)) =
      (reference 2 (A ∪ B)).withDensity (fun z => ENNReal.ofReal (f β ν (A ∪ B) z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs (free_isGibbs hν) _)
  rw [hh, hd]
  ext s hs
  rw [Measure.map_apply (combine h).symm.measurable hs,
    withDensity_apply _ ((combine h).symm.measurable hs), withDensity_apply _ hs,
    ← hm.map_eq, setLIntegral_map ((combine h).symm.measurable hs)
      (f β ν (A ∪ B)).continuous.measurable.ennreal_ofReal hm.measurable]
  simp only [← Set.preimage_comp, MeasurableEquiv.symm_comp_self, Set.preimage_id]

def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : Disjoint A B)
    (p : Pattern 2 A × Pattern 2 B) :=
  f β ν (A ∪ B) (combine h p) / (f β ν A p.1 * f β ν B p.2)

theorem ratio_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : Disjoint A B)
    (p : Pattern 2 A × Pattern 2 B) : 0 ≤ ratio β ν h p :=
  div_nonneg (windowDensity_nonneg ..) (mul_nonneg (windowDensity_nonneg ..) (windowDensity_nonneg ..))

theorem continuous_ratio (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint A B) : Continuous (ratio β ν h) :=
  ((f β ν (A ∪ B)).continuous.comp (continuous_combine h)).div
    (((f β ν A).continuous.comp continuous_fst).mul ((f β ν B).continuous.comp continuous_snd))
    (fun _ => (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)).ne')

theorem likelihood (hν : IsFreeBoundaryState β ν) (h : Disjoint A B) :
    pair ν A B = ((pair ν A B).fst.prod (pair ν A B).snd).withDensity
      (fun z => ENNReal.ofReal (ratio β ν h z)) := by
  have hd (U : Finset Site) : ν.toMeasure.map (read U) =
      (reference 2 U).withDensity (fun z => ENNReal.ofReal (f β ν U z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs (free_isGibbs hν) U)
  have hm (U : Finset Site) := (f β ν U).continuous.measurable.ennreal_ofReal
  have hm' : Measurable (fun z : Pattern 2 A × Pattern 2 B =>
      ENNReal.ofReal (f β ν A z.1) * ENNReal.ofReal (f β ν B z.2)) :=
    ((hm A).comp measurable_fst).mul ((hm B).comp measurable_snd)
  rw [pair_fst, pair_snd, hd, hd, prod_withDensity (hm A) (hm B),
    ← withDensity_mul _ hm'
      (continuous_ratio β ν h).measurable.ennreal_ofReal, density β hν h]
  congr 1
  funext p
  have ha : 0 < f β ν A p.1 := windowDensity_pos _ _ _
  have hb : 0 < f β ν B p.2 := windowDensity_pos _ _ _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (mul_pos ha hb).le,
    ratio, mul_div_cancel₀ _ (mul_pos ha hb).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Pair
end
