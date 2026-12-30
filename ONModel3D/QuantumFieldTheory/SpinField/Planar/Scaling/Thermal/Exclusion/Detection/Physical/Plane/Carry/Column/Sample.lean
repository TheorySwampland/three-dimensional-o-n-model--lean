module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Avoid

/-! Choose one aperture at each lattice spacing, common to the
three letters. The choices compare with all members of a countable
family of fixed apertures and test all fixed wall radii. -/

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
variable {d : ℕ → ℝ}

def column (K : Column g) (d : ℕ → ℝ) (j : Fin 3) (i : ℕ) := signal K j (d i) i

def change (K : Column g) (d : ℕ → ℝ) (i : ℕ) :=
  drift (K.step*d i) (span t (K.step*d i) i) (fun j => column K d j i)

structure Schedule (K : Column g) (N : ℕ → ℕ) (d : ℕ → ℝ) : Prop where
  small : Tendsto d U (𝓝[>] 0)
  span : ∀ᶠ i in U, K.step*d i/2*N i ≤ (Flux.span t (K.step*d i) i:ℝ) ∧
    (Flux.span t (K.step*d i) i:ℝ) ≤ K.step*d i*N i
  support : ∀ᶠ i in U, ∀ j, DependsOn (column K d j i) (box ⌊3*d i*N i⌋₊ : Set Site)
  price : ∀ n j, Price (U : Filter ℕ) N (aperture n) 3 (K.M+1) (column K d j)
  vanishing : ∀ n, Tendsto (fun i => prediction (change K d i) ⌊aperture n*N i⌋₊) U (𝓝 0)
  compare : ∀ n m, 2*aperture m < aperture n → ∀ j, ∀ᶠ i in U,
    prediction (g.read g.cell (entry K j (aperture m)) i - column K d j i)
      ⌊aperture n*N i⌋₊ ≤ entryCost K (aperture n) (aperture m)

private def test (K : Column g) (N : ℕ → ℕ) (ρ a e : ℝ) (i : ℕ) : Prop :=
  (K.step*e/2*N i ≤ (span t (K.step*e) i:ℝ) ∧ (span t (K.step*e) i:ℝ) ≤ K.step*e*N i) ∧
  prediction (drift (K.step*e) (span t (K.step*e) i) (fun j => signal K j e i)) ⌊ρ*N i⌋₊ ≤
    K.M*e^K.δ/ρ^(4+K.δ) + e ∧
  ∀ j, DependsOn (signal K j e i) (box ⌊3*e*N i⌋₊ : Set Site) ∧
    (IsBoundedObservable (signal K j e i) ∧
      DependsOn (signal K j e i) (box ⌊ρ*N i⌋₊ : Set Site) ∧
      ρ^3 * prediction (signal K j e i) ⌊ρ*N i⌋₊ ≤ K.M+1) ∧
    (2*a < ρ → prediction (g.read g.cell (entry K j a) i - signal K j e i) ⌊ρ*N i⌋₊ ≤
      entryCost K ρ a)

private theorem test_late (K : Column g) (hN : Exact U t N) (hn : Tendsto N (U : Filter ℕ) atTop)
    (hr : 0 < ρ) (ha : 0 < a) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in U, test K N ρ a e i := by
  have hx (j : Fin 3) : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in U, 2*a < ρ →
      prediction (g.read g.cell (entry K j a) i - signal K j e i) ⌊ρ*N i⌋₊ ≤ entryCost K ρ a := by
    by_cases h : 2*a < ρ
    · exact (signal_compare K hN j g.follows_cell ha h).mono fun _ he => he.mono fun _ hi _ => hi
    exact .of_forall fun _ => .of_forall fun _ h' => (h h').elim
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr),eventually_all.mpr hx] with e he h
  have he' : 2*e < ρ := by linarith only [he.2]
  have h₃ : 2*e < 3*e := by linarith only [he.1]
  filter_upwards [span_bounds hN hn (mul_pos K.templates.size.1 he.1),drift_price K hN he.1 he',
    eventually_all.mpr fun j => signal_price K hN j he.1 he',
    eventually_all.mpr fun j => signal_price K hN j he.1 h₃,eventually_all.mpr h]
    with i hi hj hk ht hu using ⟨hi,hj,fun j => ⟨(ht j).2.1,hk j,hu j⟩⟩

theorem schedule (K : Column g) (hN : Exact U t N) (hn : Tendsto N (U : Filter ℕ) atTop) :
    ∃ d, Schedule K N d := by
  let good := fun n e i => ∀ j ∈ Set.Iic n, ∀ k ∈ Set.Iic n,
    test K N (aperture j) (aperture k) e i
  have h (n : ℕ) : ∃ e ∈ Set.Ioo 0 (aperture n), ∀ᶠ i in U, good n e i := by
    have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in U, good n e i := by
      unfold good
      simp only [eventually_all_finite (Set.finite_Iic n)]
      exact fun j _ k _ => test_late K hN hn (aperture_pos j) (aperture_pos k)
    obtain ⟨e,he,h₀⟩ := (ht.and (Ioo_mem_nhdsGT (aperture_pos n))).exists
    exact ⟨e,h₀,he⟩
  choose a ha hh using h
  obtain ⟨m,hm,hg⟩ := choose_slow (P := fun n i => good n (a n) i) hn hh
  let d := fun i => a (m i)
  have hd : Tendsto d U (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun _ => (ha _).1.le) (fun _ => (ha _).2.le) (aperture_limit.comp hm),
      .of_forall fun _ => (ha _).1⟩
  have hx (j k : ℕ) : ∀ᶠ i in U, test K N (aperture j) (aperture k) (d i) i := by
    filter_upwards [hg,hm.eventually_ge_atTop j,hm.eventually_ge_atTop k]
      with i hi hj hk using hi j hj k hk
  refine ⟨d,hd,(hx 0 0).mono fun _ hi => hi.1,
    (hx 0 0).mono fun _ hi j => (hi.2.2 j).1,
    fun n j => (hx n 0).mono fun _ hi => (hi.2.2 j).2.1,fun n => ?_,
    fun n m hnm j => (hx n m).mono fun _ hi => (hi.2.2 j).2.2 hnm⟩
  exact squeeze_zero' (.of_forall fun _ => prediction_nonneg ..)
    ((hx n 0).mono fun _ hi => hi.2.1) ((cost_zero K (aperture n) (4+K.δ)).comp hd)

theorem Schedule.widths (h : Schedule K N d) (hn : Tendsto N (U : Filter ℕ) atTop) :
    ∃ C > (0:ℝ), ∀ j, Widths (U : Filter ℕ) N 3 C (column K d j) := by
  obtain ⟨C,hC,hc⟩ := widths_of_countable hn (add_pos K.templates.size.2.2.1 one_pos) 3
  exact ⟨C,hC,fun j => hc _ (fun n => h.price n j)⟩

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
