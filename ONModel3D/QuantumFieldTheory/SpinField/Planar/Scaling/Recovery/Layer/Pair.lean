module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Relative

/-! The two disjoint records have a continuous positive density
relative to their own marginals. Its logarithm is the true-spin
information density of the rectangular-record estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian Scaling.Equator.Window MeasureTheory Filter
open StatisticalMechanics InformationTheory Stress.Fixed.Construction.Displacement
open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Finset Site}

theorem pair_fst (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site) :
    (pair ν A B).fst = ν.toMeasure.map (read A) := by
  rw [pair, Measure.fst, Measure.map_map measurable_fst
    ((continuous_read A).measurable.prodMk (continuous_read B).measurable)]
  rfl

theorem pair_snd (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site) :
    (pair ν A B).snd = ν.toMeasure.map (read B) := by
  rw [pair, Measure.snd, Measure.map_map measurable_snd
    ((continuous_read A).measurable.prodMk (continuous_read B).measurable)]
  rfl

private abbrev combine (h : Disjoint A B) :=
  MeasurableEquiv.piFinsetUnion (fun _ => Spin 2) h

private theorem combine_read (h : Disjoint A B) (σ : SpinConfiguration 2) :
    combine h (read A σ, read B σ) = read (A ∪ B) σ := by
  funext x
  rcases Finset.mem_union.mp x.property with hx | hx
  · exact Equiv.piFinsetUnion_left (fun _ => Spin 2) h (f := read A σ) (g := read B σ) hx _
  · exact Equiv.piFinsetUnion_right (fun _ => Spin 2) h (f := read A σ) (g := read B σ) hx _

private theorem continuous_combine (h : Disjoint A B) : Continuous (combine h) := by
  apply continuous_pi
  intro x
  rcases Finset.mem_union.mp x.property with hx | hx
  · have he (p : Pattern 2 A × Pattern 2 B) :
        combine h p x = p.1 ⟨x,hx⟩ :=
      Equiv.piFinsetUnion_left (fun _ => Spin 2) h (f := p.1) (g := p.2) hx _
    simp_rw [he]
    exact (continuous_apply _).comp continuous_fst
  · have he (p : Pattern 2 A × Pattern 2 B) :
        combine h p x = p.2 ⟨x,hx⟩ :=
      Equiv.piFinsetUnion_right (fun _ => Spin 2) h (f := p.1) (g := p.2) hx _
    simp_rw [he]
    exact (continuous_apply _).comp continuous_snd

private abbrev f (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  windowDensity 2 A (betaChi,ν)

private theorem density (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint A B) :
    pair ν A B = ((reference 2 A).prod (reference 2 B)).withDensity
      (fun z => ENNReal.ofReal (f ν (A ∪ B) (combine h z))) := by
  have hm : MeasurePreserving (combine h) ((reference 2 A).prod (reference 2 B))
      (reference 2 (A ∪ B)) := measurePreserving_piFinsetUnion h (fun _ => sphereLaw 2)
  have hh : pair ν A B = (ν.toMeasure.map (read (A ∪ B))).map (combine h).symm := by
    rw [Measure.map_map (combine h).symm.measurable (continuous_read _).measurable]
    refine congrArg (fun g => ν.toMeasure.map g) (funext fun σ => ?_)
    simp only [Function.comp_apply, ← combine_read h, MeasurableEquiv.symm_apply_apply]
  have hd : ν.toMeasure.map (read (A ∪ B)) =
      (reference 2 (A ∪ B)).withDensity (fun z => ENNReal.ofReal (f ν (A ∪ B) z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs (free_isGibbs hν) _)
  rw [hh, hd]
  ext s hs
  rw [Measure.map_apply (combine h).symm.measurable hs,
    withDensity_apply _ ((combine h).symm.measurable hs), withDensity_apply _ hs,
    ← hm.map_eq, setLIntegral_map ((combine h).symm.measurable hs)
      (f ν (A ∪ B)).continuous.measurable.ennreal_ofReal hm.measurable]
  simp only [← Set.preimage_comp, MeasurableEquiv.symm_comp_self, Set.preimage_id]

private def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : Disjoint A B)
    (p : Pattern 2 A × Pattern 2 B) :=
  f ν (A ∪ B) (combine h p) / (f ν A p.1 * f ν B p.2)

private theorem continuous_ratio (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint A B) : Continuous (ratio ν h) :=
  ((f ν (A ∪ B)).continuous.comp (continuous_combine h)).div
    (((f ν A).continuous.comp continuous_fst).mul ((f ν B).continuous.comp continuous_snd))
    (fun _ => (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)).ne')

private theorem likelihood (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint A B) :
    pair ν A B = ((pair ν A B).fst.prod (pair ν A B).snd).withDensity
      (fun z => ENNReal.ofReal (ratio ν h z)) := by
  have hd (U : Finset Site) : ν.toMeasure.map (read U) =
      (reference 2 U).withDensity (fun z => ENNReal.ofReal (f ν U z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs (free_isGibbs hν) U)
  have hm (U : Finset Site) := (f ν U).continuous.measurable.ennreal_ofReal
  have hm' : Measurable (fun z : Pattern 2 A × Pattern 2 B =>
      ENNReal.ofReal (f ν A z.1) * ENNReal.ofReal (f ν B z.2)) :=
    ((hm A).comp measurable_fst).mul ((hm B).comp measurable_snd)
  rw [pair_fst, pair_snd, hd, hd, prod_withDensity (hm A) (hm B),
    ← withDensity_mul _ hm'
      (continuous_ratio ν h).measurable.ennreal_ofReal, density hν h]
  congr 1
  funext p
  have ha : 0 < f ν A p.1 := windowDensity_pos _ _ _
  have hb : 0 < f ν B p.2 := windowDensity_pos _ _ _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (mul_pos ha hb).le,
    ratio, mul_div_cancel₀ _ (mul_pos ha hb).ne']

theorem pair_info (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint A B) :
    let P := pair ν A B
    klDiv P (P.fst.prod P.snd) ≠ ⊤ ∧
      (klDiv P (P.fst.prod P.snd)).toReal = Report.Layer.cmi ν ∅ B A := by
  have hm := (continuous_read (N := 2) A).measurable.prodMk (continuous_read B).measurable
  have : IsProbabilityMeasure (pair ν A B) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp : ∀ p, 0 < ratio ν h p := fun _ =>
    div_pos (windowDensity_pos _ _ _) (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _))
  have hc := continuous_ratio ν h
  have he : (∫ p, Real.log (ratio ν h p) ∂pair ν A B) = Report.Layer.cmi ν ∅ A B := by
    rw [pair, integral_map hm.aemeasurable (hc.log fun p => (hp p).ne').aestronglyMeasurable,
      ← Ramp.Budget.integral_info]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [ratio, combine_read, f, Ramp.Budget.info, Ramp.Budget.actual,
      Real.log_div (windowDensity_pos _ _ _).ne'
        (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)).ne',
      Real.log_mul (windowDensity_pos _ _ _).ne' (windowDensity_pos _ _ _).ne']
    ring
  have hn : 0 ≤ Report.Layer.cmi ν ∅ A B := by
    let T := Ramp.White.table hν 1
    rw [← T.exact_cost]
    exact T.ssa.cmi_nonneg_of_disjoint (Ramp.truth_disjoint h)
  dsimp only
  rw [LayerBridge.Exterior.klDiv_eq_log hc hp (likelihood hν h), he,
    ENNReal.toReal_ofReal hn]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  simp only [Report.Layer.cmi, Finset.empty_union, Finset.union_comm A B, add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
