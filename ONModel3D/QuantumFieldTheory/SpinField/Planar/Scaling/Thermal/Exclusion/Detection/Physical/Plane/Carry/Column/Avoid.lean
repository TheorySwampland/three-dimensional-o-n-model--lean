module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Aligned

/-! A finite stress template misses its centre. Use a second,
smaller aperture to compare its sites with the periodic reading,
without assuming that rounding commutes with translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open Critical
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table (Clean clean_mono clean_finite)
open Selection.Network.Eliminate.Origin.Cap
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column Location)
open Equator.Loop.Time.Light.Plane (count)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (centralRow)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (jump)
open scoped Classical Topology

namespace Flux

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} {K : Column g}
    {N : ℕ → ℕ} {ρ ε e a b : ℝ} {π : ℕ → Location → Site}

theorem avoids (K : Column g) (j : Fin 3) (he : 0 < e) :
    ∃ d > (0:ℝ), entry K j e ∈ Clean ((Metric.ball 0 d)ᶜ) := by
  have h : entry K j e ∈ Clean (Inner 0 (e*Selection.Network.Mobius.Table.unit)) :=
    Traction.clean_scaled he (clean_mono
      (Selection.Network.Mobius.Table.inner_mono (by linarith only [Selection.Network.Mobius.Table.unit_pos]))
      (K.templates.clean j 2))
  obtain ⟨V,hV,hZ⟩ := clean_finite h
  have h₀ : 0 ∈ (V : Set Location)ᶜ := fun h => (hV h).1 rfl
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (V.finite_toSet.isClosed.isOpen_compl.mem_nhds h₀)
  have hs : (V : Set Location) ⊆ (Metric.ball 0 d)ᶜ := fun _ hx hv => hb hv hx
  exact ⟨d,hd,clean_mono hs hZ⟩

def entryCost (K : Column g) (ρ e : ℝ) := K.M * e^K.δ / ρ^(3+K.δ) + e

theorem cost_zero (K : Column g) (ρ z : ℝ) :
    Tendsto (fun e : ℝ => K.M*e^K.δ/ρ^z + e) (𝓝[>] 0) (𝓝 0) := by
  have hδ := K.templates.size.2.2.2
  have he : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := ((Real.continuousAt_rpow_const 0 K.δ (Or.inr hδ.le)).tendsto.comp he)
  rw [Real.zero_rpow hδ.ne'] at hd
  simpa only [Function.comp_def,mul_zero,zero_div,zero_add] using
    (((hd.const_mul K.M).div_const (ρ^z)).add he)

theorem signal_compare (K : Column g) (hN : Exact U t N) (j : Fin 3)
    (hπ : g.Follows π) (he : 0 < e) (hr : 2*e < ρ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ i in U,
      prediction (g.read π (entry K j e) i - signal K j a i) ⌊ρ*N i⌋₊ ≤ entryCost K ρ e := by
  obtain ⟨d,hd,hd'⟩ := avoids K j he
  filter_upwards [Ioc_mem_nhdsGT he,Ioo_mem_nhdsGT (half_pos hd)] with a ha ha'
  have hχ := g.follows_aligned (mul_pos K.templates.size.1 ha.1)
  obtain ⟨χ,hχ',hy,hz⟩ := g.combine hπ hχ hd'
    (Traction.scaled_ball K.templates j 2 ha.1 (show 2*a < d by linarith only [ha'.2]))
    (Set.disjoint_left.mpr fun _ hn hm => hn hm)
  have hl := g.price hχ' (by linarith : 0 ≤ ρ)
    (K.templates.compare j 2 e a ha.1 ha.2 ρ hr) he
  filter_upwards [hl,hN] with i hi h
  have hs : g.read χ (entry K j e - entry K j a) i =
      g.read π (entry K j e) i - signal K j a i := by
    rw [← hy i]
    unfold signal entry
    rw [← hz i]
    exact funext fun _ => map_sub (MvPolynomial.eval _) _ _
  rw [h] at hi
  rwa [← hs]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
