module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Period

/-! Read the physical time column on a periodic sampling grid.
Its three lattice displacements have exactly the same integer
length, so the table price applies to their sum. -/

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

def Exact (U : Ultrafilter ℕ) (t : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ᶠ i in U, Real.exp (t i) = (N i:ℝ)

def entry (K : Column g) (j : Fin 3) (e : ℝ) : Table :=
  Traction.scaled K.Δ e (K.table j 2)

def signal (K : Column g) (j : Fin 3) (e : ℝ) : ℕ → Probe :=
  g.read (g.aligned (K.step*e)) (entry K j e)

def span (t : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℕ :=
  2 * count t a i

def drift (a : ℝ) (w : ℕ) (X : Fin 3 → Probe) : Probe :=
  a⁻¹ • ∑ j, incr (jump j w) (X j)

theorem drift_eq (K : Column g) (he : 0 < e) (i : ℕ) :
    g.read (g.aligned (K.step*e))
      ((K.step*e)⁻¹ • ∑ j, (Traction.slide j (K.step*e) (entry K j e) - entry K j e)) i =
      drift (K.step*e) (span t (K.step*e) i) (fun j => signal K j e i) := by
  let π := g.aligned (K.step*e)
  have hm (j : Fin 3) :
      g.read π (Traction.slide j (K.step*e) (entry K j e) - entry K j e) i =
        incr (jump j (span t (K.step*e) i)) (signal K j e i) := by
    have hs (Z Y : Table) : g.read π (Z-Y) i = g.read π Z i - g.read π Y i :=
      funext fun _ => map_sub (MvPolynomial.eval _) Z Y
    unfold π at hs ⊢
    rw [hs,g.aligned_slide (mul_pos K.templates.size.1 he)]
    rfl
  unfold drift Grid.read
  rw [Selection.Network.Mobius.Table.sample_smul]
  refine congrArg (fun z : Probe => (K.step*e)⁻¹ • z) ?_
  funext σ
  rw [Finset.sum_apply,Selection.Network.Mobius.Table.sample,map_sum]
  exact Finset.sum_congr rfl fun j _ => congrFun (hm j) σ

theorem span_bounds (hN : Exact U t N) (hn : Tendsto N (U : Filter ℕ) atTop) (ha : 0 < a) :
    ∀ᶠ i in U, a/2*N i ≤ (span t a i:ℝ) ∧ (span t a i:ℝ) ≤ a*N i := by
  have hl := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha
  filter_upwards [hN,hl.eventually_ge_atTop 4] with i hi h
  change 4 ≤ a*N i at h
  simp only [span,count,Equator.Loop.Time.Light.Energy.ticks,hi,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := Nat.floor_le (by positivity : 0 ≤ (N i:ℝ)/2*a)
  have h₂ := Nat.lt_floor_add_one ((N i:ℝ)/2*a)
  constructor <;> linarith

theorem drift_price (K : Column g) (hN : Exact U t N) (he : 0 < e) (hr : 2*e < ρ) :
    ∀ᶠ i in U, prediction (drift (K.step*e) (span t (K.step*e) i)
      (fun j => signal K j e i)) ⌊ρ*N i⌋₊ ≤ K.M*e^K.δ/ρ^(4+K.δ) + e := by
  have hl := g.price (g.follows_aligned (mul_pos K.templates.size.1 he))
    (by linarith : 0 ≤ ρ) (K.templates.divergence 2 e he ρ hr) he
  filter_upwards [hl,hN] with i hi hj
  rw [hj] at hi
  rwa [← drift_eq K he]

theorem signal_price (K : Column g) (hN : Exact U t N) (j : Fin 3)
    (he : 0 < e) (hr : 2*e < ρ) :
    Price (U : Filter ℕ) N ρ 3 (K.M+1) (signal K j e) := by
  have hρ : 0 < ρ := by linarith
  have hπ := g.follows_aligned (mul_pos K.templates.size.1 he)
  have hl := g.price hπ hρ.le (K.templates.price j 2 e he ρ hr)
    (by positivity : 0 < 1/ρ^3)
  filter_upwards [hl,g.inside hπ hρ.le (Traction.scaled_ball K.templates j 2 he hr),hN]
    with i hp hi hj
  rw [hj] at hp hi
  rw [show ρ^(3:ℝ) = ρ^3 by simpa only [Nat.cast_ofNat] using Real.rpow_natCast ρ 3,← add_div] at hp
  exact ⟨g.bounded _ _ _,hi,(le_div_iff₀' (by positivity : 0 < ρ^3)).mp hp⟩

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
