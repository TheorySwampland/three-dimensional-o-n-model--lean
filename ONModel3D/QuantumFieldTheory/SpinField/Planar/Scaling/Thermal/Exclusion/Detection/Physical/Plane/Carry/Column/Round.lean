module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Agree

/-! The grid used for a displaced mark is seen from its rounded
centre. Differences of two roundings cost a vanishing first
prediction because physical increments have bounded quotients. -/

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
open scoped Classical Topology

namespace Flux

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} {K : Column g}
    {N : ℕ → ℕ} {ρ ε e a b : ℝ} {π : ℕ → Location → Site}
variable {d : ℕ → ℝ}
variable {x y : ℕ → Site} {v : Point 2} {X : ℕ → Probe}

theorem cell_tracks (g : Grid hν U t) (hN : Exact U t N) (v : Point 2) :
    Tendsto (fun i => Parallel.scale (N i) (g.cell i v)) U (𝓝 v) := by
  refine ((g.follows_cell v (Set.mem_univ v)).mono_left g.large).congr' ?_
  filter_upwards [hN] with i hi
  funext j
  rw [Stress.position,g.scale,hi,Parallel.scale,div_eq_inv_mul]

private theorem jitter (hn : Tendsto N (U : Filter ℕ) atTop)
    (hX : Walk.Priced (U : Filter ℕ) N X) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hx : Tendsto (fun i => Parallel.scale (N i) (x i)) U (𝓝 v))
    (hy : Tendsto (fun i => Parallel.scale (N i) (y i)) U (𝓝 v)) (hε : 0 < ε) :
    Price (U : Filter ℕ) N ρ 0 ε (fun i => incr (x i-y i) (X i)) := by
  obtain ⟨p,C,hC,hp⟩ := hX
  have hs : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < id u := self_mem_nhdsWithin
  obtain ⟨B,hB,hb⟩ := hp.quotient Current.bounded_twist hn hC hs ha 1
    (fun _ i => [x i-y i]) (by
      filter_upwards [ha] with u hu'
      filter_upwards [Parallel.near_box hn hx hy (show dist v v < id u by rwa [dist_self])]
        with i hi
      exact ⟨rfl,by simpa using hi⟩)
  have hl := eventually_curry_iff.mp (hb ρ hr hu)
  obtain ⟨s,hs₀,hs₁⟩ := (hl.and (Ioo_mem_nhdsGT
    (show 0 < ε/(B/ρ^(p+1)) by positivity))).exists
  have hs' : 0 < s := hs₁.1
  filter_upwards [hs₀] with i hi
  let Z := incr (x i-y i) (X i)
  change IsBoundedObservable ((id s)⁻¹^1 • jumps [x i-y i] (X i)) ∧ _ at hi
  simp only [id_eq,pow_one,jumps] at hi
  have he : Z = s • s⁻¹ • Z := (smul_inv_smul₀ hs'.ne' _).symm
  change IsBoundedObservable Z ∧ DependsOn Z _ ∧ _ * prediction Z _ ≤ _
  rw [he,prediction_smul,abs_of_pos hs',pow_zero,one_mul]
  refine ⟨hi.1.smul _,fun _ _ h => congrArg (s * ·) (hi.2.1 h),?_⟩
  exact (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (by positivity : 0 < ρ^(p+1))).mpr hi.2.2) hs'.le).trans
      ((lt_div_iff₀ (by positivity : 0 < B/ρ^(p+1))).mp hs₁.2).le

theorem Schedule.displaced (h : Schedule K N d) (hN : Exact U t N)
    (hn : Tendsto N (U : Filter ℕ) atTop) (n : ℕ) (j : Fin 3)
    (hπ : g.Follows π)
    (hx : Tendsto (fun i => Parallel.scale (N i) (x i)) U (𝓝 v)) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Price (U : Filter ℕ) N (aperture n) 0 ε
      (fun i => g.read π (entry K j e) i -
        moveReading (x i - g.cell i v) (column K d j i)) := by
  obtain ⟨C,hC,hc⟩ := h.widths hn
  have he := jitter hn ⟨3,C,hC,hc j⟩ (aperture_pos n) (aperture_le n) hx
    (cell_tracks g hN v) (half_pos hε)
  filter_upwards [h.agrees hN hn n j hπ (half_pos hε)] with e hh
  have hf := hh.sub he hn (aperture_pos n)
  rw [add_halves] at hf
  refine Eq.mp ?_ hf
  congr 1
  funext i
  rw [incr]
  abel

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
