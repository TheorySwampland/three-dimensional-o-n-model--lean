module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Source

/-! A magnetic obstruction with no prescribed charged field limit.
The cutoff spin fields have local limits along every finer ultrafilter.
Only singularity of the corresponding restricted laws has to be checked. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S p u Q)
  {ι : Type} {l : Filter ι} {j : ι → ℕ} {P : ι → Pair} {d A α D : ℝ}

/-- Singular joint cluster laws suffice, without first proving
uniqueness for the two-source experiments. -/
theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist) (hb : SourceBounds l (u ∘ j) P d A)
    (hm : Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1))
    (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l)
    (hs : ∀ t > (0 : ℝ), ∀ M : FieldLaw 2, Tendsto
      (fun i => joint h t (j i) (P i)) (U : Filter ι) (𝓝 M.toFiniteMeasure) →
        (Q.toMeasure.map (Annulus.read t)).MutuallySingular (M.toMeasure.map (Annulus.read t))) :
    Exclusion.Magnetic (U : Filter ι) j P h := by
  intro t ht
  obtain ⟨M,hM⟩ := extract h hν hS hp hj hw hb hm U hU ht
  exact ⟨M,hs t ht M hM,characteristic h hS hM⟩

/-- All the mixed and one-wall hypotheses may be checked before the
ultrafilter is chosen. The singularity test uses the same realized
lattice and the same source pair at both ends. -/
theorem marks (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist) (hb : SourceBounds l (u ∘ j) P d A)
    (hm : Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1))
    (hd : 0 < d) (he : ∀ᶠ i in l, Exclusion.Detection.Mixing.error (P i) ≤ 1/8)
    (hα : d < α) (hg : Exclusion.Detection.Decay l (u ∘ j) P α d D)
    (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l)
    (hs : ∀ t > (0 : ℝ), ∀ M : FieldLaw 2, Tendsto
      (fun i => joint h t (j i) (P i)) (U : Filter ι) (𝓝 M.toFiniteMeasure) →
        (Q.toMeasure.map (Annulus.read t)).MutuallySingular (M.toMeasure.map (Annulus.read t))) :
    Marks (U : Filter ι) (u ∘ j) P d A := by
  have ha : SourceBounds (U : Filter ι) (u ∘ j) P d A :=
    ⟨hb.positive,fun r s hs hr => (hb.test r s hs hr).filter_mono hU⟩
  have hg' : Exclusion.Detection.Decay (U : Filter ι) (u ∘ j) P α d D :=
    fun r s hs hr R hR => (hg r s hs hr R hR).filter_mono hU
  exact (magnetic h hν hS hp hj hw hb hm U hU hs).marks (hj.mono_left hU)
    hν hS hp hw hd ha (he.filter_mono hU) hα hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction
