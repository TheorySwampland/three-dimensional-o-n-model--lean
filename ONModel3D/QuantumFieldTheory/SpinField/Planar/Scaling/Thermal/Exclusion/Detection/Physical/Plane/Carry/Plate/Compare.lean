module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Aperture

/-! A lattice product with one translated stress insertion can
be replaced by the corresponding marked magnetic table. The
comparison uses the first prediction at a fixed wall. -/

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
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading
open Stress.Fixed (prediction_smul)
open Stress.Fixed.Shell.Slide (bounded_shift)
open Wall.Separation.Patch.Analytic.Parallel.Experiment
  (inner_margin two_prices coeff)
open Selection.Network.Mobius.Table (place read_shift)
open scoped Classical Topology

namespace Flux

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} {K : Column g}
    {N : ℕ → ℕ} {ρ ε e a b : ℝ} {π : ℕ → Location → Site}
variable {d : ℕ → ℝ}
variable {x : ℕ → Site} {v : Point 2} {X Y : ℕ → Probe} {A B s : ℝ}

def Captured (U : Ultrafilter ℕ) (N : ℕ → ℕ) (s : ℝ) (X : ℕ → Probe)
    (T : Fin 3 → ℕ → Probe) (F : Table → ℕ → Probe) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) : Prop :=
  ∀ j : Fin 3, ∀ v, OnShell s v → ∀ x : ℕ → Site,
    Tendsto (fun i => Parallel.scale (N i) (x i)) U (𝓝 v) →
    ∀ ε > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Price (U : Filter ℕ) N (2*s) 0 ε
      (fun i => F (place v (Traction.scaled Δ e (W j 2))) i - X i * moveReading (x i) (T j i))

private theorem center_read (g : Grid hν U t) (v : Point 2) :
    ∃ π, g.Follows π ∧ ∀ (Z : Table) (i : ℕ),
      g.read g.cell (place v Z) i = moveReading (g.cell i v) (g.read π Z i) := by
  let m := g.mesh g.follows_cell zero_le_one
  let n := m.shift v 1 zero_le_one
  exact ⟨n.site,n.tracks,fun Z i => read_shift hν m v zero_le_one Z i⟩

theorem Schedule.captured (h : Schedule K N d) (hN : Exact U t N)
    (hn : Tendsto N (U : Filter ℕ) atTop) {n : ℕ} (hs : aperture n ≤ s/10000)
    (hA : 0 < A) (hX : Price (U : Filter ℕ) N (aperture n) 0 A X) :
    Captured U N s X (column K d) (fun Z i => X i * g.read g.cell Z i) K.Δ K.table := by
  intro j v hv x hx ε hε
  obtain ⟨π,hπ,hg⟩ := center_read g v
  obtain ⟨D,hD,hd⟩ := shell_product hn (cell_tracks g hN v) hv (aperture_pos n) hs hA hX
  filter_upwards [h.displaced hN hn n j hπ hx (div_pos hε hD)] with e he
  have hp := hd he
  rw [mul_div_cancel₀ _ hD.ne'] at hp
  refine Eq.mp ?_ hp
  congr 1
  funext i
  simp only [hg,entry,QFTInfra.LatticeMaximalCorrelation.shift_sub,
    QFTInfra.LatticeMaximalCorrelation.shift_shift,add_sub_cancel,mul_sub]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
