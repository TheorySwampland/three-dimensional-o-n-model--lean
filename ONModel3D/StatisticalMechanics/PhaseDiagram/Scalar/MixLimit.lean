module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mix
import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-! Mixing of two even words. The free law uses the exterior comparison
and the plus law uses purity, continuity/scalar-phase/README.md, (8)–(9). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {β : ℝ}

theorem readings_word_move {μ : State} (ht : IsTranslationInvariant μ)
    (z : Site) (D : Finset LatticeBond) :
    readings μ (word (moveEdges z D)) = readings μ (word D) := by
  have h := integral_translate z μ (word D).continuous
  rw [(translationInvariant_iff μ).mp ht z] at h
  simpa only [readings, word_move] using h.symm

private theorem free_word_mixing (hb : 0 < β) (D E : Finset LatticeBond) :
    Tendsto (fun z => readings (state false β) (word D * word (moveEdges z E))) cofinite
      (𝓝 (readings (state false β) (word D) * readings (state false β) (word E))) := by
  have ht := state_stationary false hb.le
  have hv : 0 < Real.tanh β ^ E.card := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact pow_pos (div_pos (Real.sinh_pos_iff.mpr hb) (Real.cosh_pos _)) _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl := (tendsto_vol_readings false hb.le (word D)).const_sub
    (readings (state false β) (word D))
  rw [sub_self] at hl
  obtain ⟨r,hd,hr⟩ := ((eventually_core D).and
    (hl.eventually_lt_const (mul_pos hv hε))).exists
  filter_upwards [eventually_disjoint (core r) E] with z hz
  have hu := word_complement hb hd hz
  have hlo := word_correlation false hb.le D (moveEdges z E)
  rw [readings_word_move ht, moveEdges, Finset.card_map] at hu
  rw [readings_word_move ht] at hlo
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact lt_of_mul_lt_mul_left (hu.trans_lt hr) hv.le

private theorem plus_word_mixing (hb : 0 ≤ β) (D E : Finset LatticeBond) :
    Tendsto (fun z => readings (plus β) (word D * word (moveEdges z E))) cofinite
      (𝓝 (readings (plus β) (word D) * readings (plus β) (word E))) := by
  have ht := plus_stationary hb
  have hi (F : Test) : MemLp (⇑F) 2 (plus β).toMeasure :=
    F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := (tendsto_covariance_of_pure ht (plus_pure hb) (plus_gibbs hb)
    (hi (word D)) (hi (word E))).add_const
      (readings (plus β) (word D) * readings (plus β) (word E))
  rw [zero_add] at h
  refine h.congr fun z => ?_
  have hw : ⇑(word E) ∘ shift z = ⇑(word (moveEdges z E)) := (funext (word_move z E)).symm
  rw [hw, covariance_eq_sub (hi _) (hi _)]
  change readings (plus β) (word D * word (moveEdges z E)) -
    readings (plus β) (word D) * readings (plus β) (word (moveEdges z E)) + _ = _
  rw [readings_word_move ht, sub_add_cancel]

theorem word_mixing (b : Colour) (hb : 0 < β) (D E : Finset LatticeBond) :
    Tendsto (fun z => readings (state b β) (word D * word (moveEdges z E))) cofinite
      (𝓝 (readings (state b β) (word D) * readings (state b β) (word E))) := by
  cases b
  · exact free_word_mixing hb D E
  · exact plus_word_mixing hb.le D E

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
