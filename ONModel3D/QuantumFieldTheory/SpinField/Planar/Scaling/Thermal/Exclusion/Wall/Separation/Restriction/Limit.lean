module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction.Joint

/-! The total source pairing fixes the mass of every local limit.
All positive physical radii can use the same ultrafilter of the
original source experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

open Critical Filter MeasureTheory Uniqueness
open NonGaussian (betaChi)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q M : FieldLaw 2} (h : Realizes ν S p u Q)
  {ι : Type*} {l : Filter ι} {j : ι → ℕ} {P : ι → Pair} {d A t : ℝ}

theorem mass (t : ℝ) (n : ℕ) (q : Pair) :
    ((joint h t n q).mass : ℝ) = ∫ σ, q.source σ ∂vacuum := by
  change ((fieldMeasure q).toMeasure.map (vector h t n)).real Set.univ = _
  rw [map_measureReal_apply (vector_continuous ..).measurable MeasurableSet.univ,Set.preimage_univ,
    ← source_fst,map_measureReal_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
  exact Exclusion.Detection.total q

theorem exponential (hS : IsRawField S) (n : ℕ) (q : Pair) (g : Annulus t) :
    (∫ ω, Window.exponential g.val ω ∂(joint h t n q).toMeasure) =
      ∫ σ, q.source σ • Window.exponential g.val (Window.normalized h n σ) ∂vacuum := by
  change (∫ ω, Window.exponential g.val ω
    ∂(vacuum.withDensity (fun σ => ENNReal.ofReal (q.source σ))).map (vector h t n)) = _
  rw [integral_map (vector_continuous ..).measurable.aemeasurable
    (Window.exponential g.val).continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul q.source_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [ENNReal.toReal_ofReal (q.source_nonneg σ)]
  refine congrArg (q.source σ • ·) ?_
  exact congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (vector_eq h t n hS σ g)

/-- Extraction takes place on any already chosen ultrafilter, even
for a nonsequential preparation of the two positive sources. -/
theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist) (hb : SourceBounds l (u ∘ j) P d A)
    (hm : Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1))
    (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l) (ht : 0 < t) :
    ∃ M : FieldLaw 2, Tendsto (fun i => joint h t (j i) (P i))
      (U : Filter ι) (𝓝 M.toFiniteMeasure) := by
  let F := fun i => joint h t (j i) (P i)
  obtain ⟨K,hK,hk⟩ := compact h hν hS hp hj hw hb ht
  have hk' : Tendsto F (U : Filter ι) (𝓟 K) := tendsto_principal.mpr (hk.filter_mono hU)
  obtain ⟨μ,_,hμ⟩ := hK.ultrafilter_le_nhds (U.map F) hk'
  have hh : Tendsto F (U : Filter ι) (𝓝 μ) := hμ
  have he : IsProbabilityMeasure μ.toMeasure := by
    apply isProbabilityMeasure_iff_real.mpr
    change (μ.mass : ℝ) = 1
    exact tendsto_nhds_unique (NNReal.tendsto_coe.mpr hh.mass)
      ((hm.mono_left hU).congr fun i => (mass h t (j i) (P i)).symm)
  exact ⟨⟨μ.toMeasure,he⟩,hh⟩

theorem characteristic (hS : IsRawField S)
    (hm : Tendsto (fun i => joint h t (j i) (P i)) l (𝓝 M.toFiniteMeasure))
    (g : Annulus t) :
    Tendsto (fun i => ∫ σ, (P i).source σ •
      Window.exponential g.val (Window.normalized h (j i) σ) ∂vacuum) l
        (𝓝 (∫ ω, Window.exponential g.val ω ∂M.toMeasure)) := by
  have hh := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hm
    (Window.exponential g.val)
  exact hh.congr fun _ => exponential h hS _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction
