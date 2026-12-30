module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

/-! Strip deviations are small first on a fixed lattice realization
and then as the strip shrinks. Local absolute continuity transfers
the estimate to a pair of charged insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)

variable (h : Realizes ν S p u M) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hj : Tendsto j l atTop) {Q : ι → Pair} {D : ι → Set Site}

def sample (g : SpinTest 2) (i : ℕ) : Reading := deviation g ∘ Window.normalized h i

include hS in
theorem valid (g : SpinTest 2) (i : ℕ) : Valid (sample h g i) :=
  ⟨(deviation g).continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,
    fun _ => deviation_valid g _⟩

include hν hS hj in
theorem vacuum_limit (g : SpinTest 2) :
    Tendsto (fun i => ∫ σ, sample h g (j i) σ ∂vacuum) l
      (𝓝 (∫ ω, deviation g ω ∂M.toMeasure)) := by
  have he := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
    (h.limit.1.comp hj) (deviation g)
  refine he.congr fun i => ?_
  change (∫ ω, deviation g ω ∂(law ν S (probeUnit ν S p) (Window.mesh h (j i))).toMeasure) = _
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
    (deviation g).continuous.aestronglyMeasurable]
  exact congrArg (fun L : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, sample h g (j i) σ ∂L.toMeasure)
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

include hν hS hp hj

theorem Thin.empty (hw : Thin v w) :
    Tendsto (fun z : ℕ × ι => ∫ σ, sample h (w z.1) (j z.2) σ ∂vacuum)
      (atTop.curry l) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [(hw.deviation_zero hν hS hp h.cluster).eventually_lt_const hε] with n hn
  filter_upwards [(vacuum_limit h hν hS hj (w n)).eventually_lt_const hn] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun σ =>
    ((valid h hS (w n) (j i)).2 σ).1)]
  exact hi

theorem Thin.full (hw : Thin v w)
    (hd : Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (Q i)).toMeasure))
    (hs : ∀ n i, DependsOn (sample h (w n) (j i)) (D i)) :
    Tendsto (fun z : ℕ × ι => ∫ σ, sample h (w z.1) (j z.2) σ
      ∂(fieldMeasure (Q z.2)).toMeasure) (atTop.curry l) (𝓝 0) := by
  have ht : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l := tendsto_snd.mono_left curry_le_prod
  have hd' : Dominates (atTop.curry l) (D ∘ Prod.snd) (fun _ : ℕ × ι => vacuum)
      (fun z => (fieldMeasure (Q z.2)).toMeasure) := by
    intro ε hε
    obtain ⟨δ,hδ,h₁⟩ := hd ε hε
    exact ⟨δ,hδ,ht.eventually h₁⟩
  exact hd'.transfer (fun _ => valid h hS _ _) (fun z => hs z.1 z.2) (hw.empty h hν hS hp hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
