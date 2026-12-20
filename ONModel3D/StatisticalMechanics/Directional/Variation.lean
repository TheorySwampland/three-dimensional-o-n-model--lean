module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous tests taking values in the unit interval control the
largest event gap on the window. See ising-ii/random.md, lines 28–32 and 114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory CenterKernel TopologicalSpace

private theorem half_tvDist_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetrizableSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {d : ℝ}
    (h : ∀ f : C(X,ℝ), (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, f x ∂P) - (∫ x, f x ∂Q) ≤ d) :
    tvDist P Q / 2 ≤ d := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition Q P
  have he : tvDist P Q / 2 = P.real A - Q.real A := by
    rw [tvDist_comm, hA.tvDist_eq, probReal_compl_eq_one_sub hA.measurableSet,
      probReal_compl_eq_one_sub hA.measurableSet]
    ring
  rw [he]
  have hd : 0 ≤ d := by simpa using h 0 (fun x => by simp)
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ := exists_between (show Q.real A < P.real A - d by linarith)
  have hr₀ : 0 ≤ r := (measureReal_nonneg (μ := Q) (s := A)).trans hr.le
  obtain ⟨V, hAV, hV, hQV⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal r)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top Q A)).mpr hr)
  obtain ⟨K, hKA, hK, hPK⟩ := hA.measurableSet.exists_lt_isClosed_of_ne_top
    (measure_ne_top P A) ((ENNReal.ofReal_lt_iff_lt_toReal (add_nonneg hr₀ hd)
      (measure_ne_top P A)).mpr (lt_sub_iff_add_lt.mp hr'))
  obtain ⟨f, hfV, hfK, hf⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hK
    (Set.disjoint_compl_left_iff_subset.mpr (hKA.trans hAV))
  have hi : Integrable f P := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : r + d < ∫ x, f x ∂P := by
    refine (ENNReal.ofReal_lt_ofReal_iff'.mp ?_).1
    exact hPK.trans_le (hi.measure_le_integral (ae_of_all _ fun x => (hf x).1)
      (fun x hx => (hfK hx).ge))
  have hq : (∫ x, f x ∂Q) < r := by
    refine (ENNReal.ofReal_lt_ofReal_iff'.mp ?_).1
    exact lt_of_le_of_lt (integral_le_measure (fun x _ => (hf x).2)
      (fun x hx => (hfV hx).le)) hQV
  linarith [h f hf]

theorem windowTV_le {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {S : Finset Site} {d : ℝ}
    (h : ∀ F : C(SpinConfiguration N,ℝ), DependsOn (⇑F) (S : Set Site) →
      (∀ x, F x ∈ Set.Icc (0:ℝ) 1) →
      (∫ σ, F σ ∂μ.toMeasure) - (∫ σ, F σ ∂ν.toMeasure) ≤ d) :
    windowTV S μ ν ≤ d := by
  have hm : Measurable (read (N := N) S) := (continuous_read S).measurable
  let : IsProbabilityMeasure (μ.toMeasure.map (read S)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.toMeasure.map (read S)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  unfold windowTV
  refine half_tvDist_le _ _ fun f hf => ?_
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  refine h ⟨fun σ => f (read S σ), f.continuous.comp (continuous_read S)⟩ ?_
    (fun σ => hf (read S σ))
  intro σ τ he
  exact congrArg f (funext fun i : ↥S => he i.val i.property)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
