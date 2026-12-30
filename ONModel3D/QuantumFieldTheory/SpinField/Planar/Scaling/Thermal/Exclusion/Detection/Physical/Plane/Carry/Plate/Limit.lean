module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Response

/-! Pair the true lattice insertion with a physical test vector.
Comparison at a fixed wall permits taking the magnetic limit at
fixed aperture before shrinking the aperture. -/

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
open scoped Classical Topology

namespace Flux

variable {U : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Forecast.Experiment U P H} {T : Fin 3 → ℕ → Probe} {s R : ℝ}
    {x : ℕ → Site} {v : Point 2}

def tested (E : Forecast.Experiment U P H) (R : ℝ) (z : H) (i : ℕ) (X : Probe) :=
  ⟪borel ⌊R*E.N i⌋₊ X,E.C.lift i (Forecast.realTest E.j z)⟫_ℝ

private theorem pass (E : Forecast.Experiment U P H) (z : H) (hs : 0 < s)
    (hR : 16*s < R) {Z : ℝ → Table} {X : ℕ → Probe} {y : ℝ}
    (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), E.ready R (Z e))
    (hl : Tendsto (fun e => E.test R (Z e) z) (𝓝[>] (0:ℝ)) (𝓝 y))
    (hp : ∀ ε > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Price (U : Filter ℕ) E.N s 0 ε
      (fun i => E.family (Z e) i - X i)) :
    Tendsto (fun i => tested E R z i (X i)) U (𝓝 y) := by
  have hn := E.planes.top
  have hR₀ : 0 < R := by linarith
  obtain ⟨D,hD,hb⟩ := mirror_bound_of_twist free_at_chi Current.bounded_twist
  let M := ‖Forecast.realTest E.j z‖+1
  have hM : 0 < M := by unfold M; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/2/(D*M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨e,he,hq,hε'⟩ := (hr.and ((hp _ hδ).and
    (Metric.tendsto_nhds.mp hl _ (by positivity : 0 < ε/4)))).exists
  obtain ⟨u,hu⟩ := he.reads
  have ht : Tendsto (fun i => tested E R z i (E.family (Z e) i)) U (𝓝 (E.test R (Z e) z)) := by
    rw [E.test_apply hR₀ hu]
    exact Forecast.test_limit hu (radius_limit hn hR₀) z
  obtain ⟨_,_,_,_,_,_,hX,_⟩ := he
  have hm := (E.C.norm (Forecast.realTest E.j z)).eventually_le_const
    (show ‖Forecast.realTest E.j z‖ < M from lt_add_one _)
  filter_upwards [hq,hm,hX,Metric.tendsto_nhds.mp ht _ (by positivity : 0 < ε/4),
    ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually_gt_atTop 0] with i ha hm' hf ht' hi
  let q := ⌊R*E.N i⌋₊
  let r := ⌊s*E.N i⌋₊
  change 0 < r at hi
  have h₁ : 16*r ≤ q := Nat.le_floor (by
    push_cast
    have hx : (r:ℝ) ≤ s*E.N i := Nat.floor_le (by positivity)
    linarith only [hx,mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) (E.N i))])
  have hx : IsBoundedObservable (X i) := by
    simpa only [sub_sub_cancel] using hf.1.sub ha.1
  refine (dist_triangle _ (tested E R z i (E.family (Z e) i)) _).trans_lt ?_
  have hc : dist (tested E R z i (X i)) (tested E R z i (E.family (Z e) i)) ≤ ε/2 := by
    rw [dist_comm,Real.dist_eq,tested,tested,← inner_sub_left,← borel_sub hf.1 hx]
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [borel_norm ha.1 ha.2.1 (by omega : r ≤ q)]
    have hv := hb _ hi _ ha.1.1 (inBox_bounded _ ha.1 ha.2.1).memLp ha.2.1 _
      (by omega : 8*r < q)
    have hd : prediction (E.family (Z e) i - X i) r ≤ δ := by
      simpa only [pow_zero,one_mul] using ha.2.2
    refine (mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left hd hD.le)) hm'
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold δ
    field_simp
  refine (add_lt_add_of_le_of_lt hc ((dist_triangle _ (E.test R (Z e) z) _).trans_lt
    (add_lt_add ht' hε'))).trans_eq ?_
  ring

structure Session (E : Forecast.Experiment U P H) (s R : ℝ) (T : Fin 3 → ℕ → Probe) : Prop where
  positive : 0 < s
  small : E.b ≤ s/10000
  far : 64*s < R
  capture : Captured U E.N s E.X T E.family E.Δ E.W

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem Session.clear (h : Session E s R T) (hv : OnShell s v) :
    E.Clear R (Fin.cons v ![] : Config 2 1) := by
  refine ⟨by linarith only [h.positive,h.small,h.far],
    ⟨fun i j _ => by omega,fun i => ?_⟩,fun i => ?_⟩
  · fin_cases i
    change 10*(2*E.b) < ‖v‖
    linarith only [hv.1,h.small,h.positive]
  fin_cases i
  change 64*‖v‖ < R
  linarith only [hv.2,h.far,h.positive]

theorem Session.moving (h : Session E s R T) (hv : OnShell s v)
    (hx : Tendsto (fun i => Parallel.scale (E.N i) (x i)) U (𝓝 v)) (j : Fin 3) (z : H) :
    Tendsto (fun i => tested E R z i (E.X i * moveReading (x i) (T j i)))
      U (𝓝 (E.response R ![] ![] z v j 2)) := by
  let μ : Fin 1 → Traction.Mark := Fin.cons (.inr (j,2)) ![]
  let p : Config 2 1 := Fin.cons v ![]
  let Z := fun e : ℝ => Traction.array E.Δ E.W (fun _ => e) μ p
  have ha (e) : Z e = place v (Traction.scaled E.Δ e (E.W j 2)) := by
    simp only [Z,Traction.array,Fin.prod_univ_one,p,μ,Fin.cons_zero,Traction.seed]
  have hp : E.Clear R p := h.clear hv
  have hl := (E.limit hp μ z).comp Traction.fine_diagonal
  obtain ⟨_,_,hu⟩ := E.test_array hp
  have he := tendsto_const_nhds (x := p) |>.prodMk (Traction.fine_diagonal (n := 1))
  refine pass (Z := Z) E z (by linarith only [h.positive] : 0 < 2*s)
    (by linarith only [h.far,h.positive]) ((he.eventually hu).mono fun _ h₀ => (h₀ μ).1)
    hl ?_
  intro ε hε
  simp only [ha]
  exact h.capture j v hv x hx ε hε

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
