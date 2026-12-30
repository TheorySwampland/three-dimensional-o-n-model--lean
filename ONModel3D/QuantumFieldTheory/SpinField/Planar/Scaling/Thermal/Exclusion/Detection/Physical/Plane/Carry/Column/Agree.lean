module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Sample

/-! Approximate the single lattice column at any fixed small
radius. The bound applies to an arbitrary consistent sampling
grid, including the one viewed from a displaced origin. -/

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

private theorem combine {X Y W Z : Probe} {q : ℕ} {A B : ℝ}
    (hh : 0 < q) (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hW : IsBoundedObservable W) (hZ : IsBoundedObservable Z)
    (hx : prediction (X-W) q ≤ A) (hy : prediction (Y-W) q ≤ B)
    (hz : prediction (Y-Z) q ≤ B) :
    prediction (X-Z) q ≤ A+B+B := by
  have h₁ := hX.sub hW
  have h₂ := hY.sub hW
  have he := prediction_sub_le_of_integrable hh h₁.1 h₂.1
    (h₁.integrable _) (h₂.integrable _)
  rw [show X-Z = ((X-W)-(Y-W))+(Y-Z) by abel]
  exact (Stress.Fixed.prediction_add_le (h₁.sub h₂) (hY.sub hZ) _).trans
    (add_le_add (he.trans (add_le_add hx hy)) hz)

theorem Schedule.agrees (h : Schedule K N d) (hN : Exact U t N)
    (hn : Tendsto N (U : Filter ℕ) atTop) (n : ℕ) (j : Fin 3)
    (hπ : g.Follows π) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Price (U : Filter ℕ) N (aperture n) 0 ε
      (fun i => g.read π (entry K j e) i - column K d j i) := by
  let ρ := aperture n
  have hr : 0 < ρ := aperture_pos n
  have hc : Tendsto (entryCost K ρ) (𝓝[>] 0) (𝓝 0) := cost_zero K ρ (3+K.δ)
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), (0 < e ∧ 2*e < ρ) ∧ entryCost K ρ e < ε/3 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr),hc.eventually_lt_const
      (by positivity : 0 < ε/3)] with e he he' using ⟨⟨he.1,by linarith only [he.2]⟩,he'⟩
  have hl : Tendsto aperture atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨aperture_limit,.of_forall aperture_pos⟩
  obtain ⟨m,⟨hp,hm⟩,hu⟩ := (hl.eventually he).exists
  filter_upwards [he] with e hv
  obtain ⟨a,h₁,h₂⟩ := ((signal_compare K hN j hπ hv.1.1 hv.1.2).and
    (signal_compare K hN j g.follows_cell hp hm)).exists
  have hi := g.inside hπ hr.le (Traction.scaled_ball K.templates j 2 hv.1.1 hv.1.2)
  filter_upwards [h₁,h₂,h.compare n m hm j,hi,hN,h.price n j,
    ((tendsto_nat_floor_mul_atTop _ hr).comp hn).eventually_gt_atTop 0]
    with i ha hb hd hi h' ht hq
  rw [h'] at hi
  have hx : IsBoundedObservable (g.read π (entry K j e) i) := g.bounded _ _ _
  have hy : IsBoundedObservable (g.read g.cell (entry K j (aperture m)) i) := g.bounded _ _ _
  have hw : IsBoundedObservable (signal K j a i) := g.bounded _ _ _
  refine ⟨hx.sub ht.1,fun _ _ he => congrArg₂ (· - ·) (hi he) (ht.2.1 he),?_⟩
  rw [pow_zero,one_mul]
  exact (combine hq hx hy hw ht.1 ha hb hd).trans (by linarith only [hu,hv.2])

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
