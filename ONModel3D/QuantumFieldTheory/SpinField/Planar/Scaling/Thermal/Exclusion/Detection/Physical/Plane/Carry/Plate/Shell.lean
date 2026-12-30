module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Limit

/-! Integrate each true marked response against the cutoff
gradient. Compactness turns convergence along every moving site
into uniform convergence on the support of each weight. -/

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
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial
open Detection.Mixing (borel borel_norm)
open Delete.Exterior (radius_limit)
open Stress.Fixed.Shell (mirror_bound_of_twist)
open scoped InnerProductSpace
open Equator.Rigid.Special.WallFilter (borel_sum borel_smul)
open Wall.Separation.Patch.Analytic.Parallel.Cubature (nodes weighted cell)
open Stress.Fixed.Construction.Response (integrable_weight)
open scoped Classical Topology

namespace Flux

variable {U : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Forecast.Experiment U P H} {T : Fin 3 → ℕ → Probe} {s R : ℝ}
    {x : ℕ → Site} {v : Point 2}
variable {L : ℝ} {f : Point 2 → ℝ}

theorem shell_support (hf : Annular s L f) (j : Fin 3)
    (hv : v ∈ tsupport (coeff f j)) : OnShell s v := by
  have hg : tsupport (coeff f j) ⊆ {u | s/100 ≤ ‖u‖} :=
    closure_minimal (fun u hu => hf.gap j u hu) (isClosed_le continuous_const continuous_norm)
  exact ⟨hg hv,hf.toWindow.radius j hv⟩

theorem Session.continuous (h : Session E s R T) (j : Fin 3) (z : H) (hv : OnShell s v) :
    ContinuousAt (fun y => E.response R ![] ![] z y j 2) v := by
  have hc := E.continuousAt (h.clear hv) (Fin.cons (.inr (j,2)) ![]) z
  exact hc.comp (f := fun y : Point 2 => (Fin.cons y ![] : Config 2 1))
    (Traction.cons_continuous continuous_id continuous_const).continuousAt

theorem Session.uniform (h : Session E s R T) (j : Fin 3) (z : H)
    {K : Set (Point 2)} (hk : IsCompact K) (hs : ∀ y ∈ K, OnShell s y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (U : Filter ℕ), ∀ b, Parallel.scale (E.N i) b ∈ K →
      |tested E R z i (E.X i * moveReading b (T j i)) -
        E.response R ![] ![] z (Parallel.scale (E.N i) b) j 2| < ε := by
  by_contra hn
  have hu := Ultrafilter.eventually_not.mpr hn
  push Not at hu
  obtain ⟨D,hD,hv⟩ := eventually_iff_exists_mem.mp hu
  choose! b h₁ h₂ using hv
  have hm : K ∈ U.map (fun i => Parallel.scale (E.N i) (b i)) :=
    Ultrafilter.mem_map.mpr (mem_of_superset hD (fun i hi => h₁ i hi))
  obtain ⟨y,hy,hl⟩ := hk.ultrafilter_le_nhds' _ hm
  have ht : Tendsto (fun i => Parallel.scale (E.N i) (b i)) U (𝓝 y) := hl
  have hg := h.moving (hs _ hy) ht j z
  have hj := (h.continuous j z (hs _ hy)).tendsto.comp ht
  obtain ⟨i,ha,hb⟩ := ((eventually_mem_set.mpr hD).and ((hg.dist hj).eventually_lt_const
    (show dist (E.response R ![] ![] z y j 2) _ < ε by simpa using he))).exists
  rw [Real.dist_eq] at hb
  exact (h₂ i ha).not_gt hb

theorem Session.weighted_limit (h : Session E s R T) (hf : Annular s L f)
    (j : Fin 3) (z : H) :
    Tendsto (fun i => weighted (s/2) (E.N i) (coeff f j)
      (fun b => tested E R z i (E.X i * moveReading b (T j i))))
      U (𝓝 (∫ y, coeff f j y * E.response R ![] ![] z y j 2)) :=
  Parallel.Cubature.weighted_limit E.planes.top (hf.toWindow.continuous j)
    (hf.toWindow.bounded j) (fun _ hy => hf.toWindow.radius j hy)
    (fun _ hy => h.continuous j z (shell_support hf j hy))
    (fun _ he => h.uniform j z (hf.toWindow.bounded j).isCompact
      (fun _ hy => shell_support hf j hy) he)

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
