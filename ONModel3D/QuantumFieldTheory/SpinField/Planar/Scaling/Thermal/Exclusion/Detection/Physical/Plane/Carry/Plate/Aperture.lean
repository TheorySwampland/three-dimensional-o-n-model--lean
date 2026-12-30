module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Round

/-! Keep the central box and the mark box at the same fixed
radius. Across the support of the cutoff gradient, their product
lies in a common larger box and has a bilinear price bound. -/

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

def OnShell (s : ℝ) (v : Point 2) : Prop := s/100 ≤ ‖v‖ ∧ ‖v‖ ≤ s/2

private theorem room (hn : Tendsto N (U : Filter ℕ) atTop)
    (hx : Tendsto (fun i => Parallel.scale (N i) (x i)) U (𝓝 v))
    (hv : OnShell s v) (ha : 0 < a) (hs : a ≤ s/10000) :
    ∀ᶠ i in U,
      let r := ⌊a*N i⌋₊
      let B := ⌈s*N i⌉₊
      2 ≤ r ∧ B+4*r < ⌊2*s*N i⌋₊ ∧ x i ∈ box B ∧ 20*(r:ℝ) < ‖x i‖ := by
  have hs' : 0 < s := by linarith
  filter_upwards [hn.eventually_gt_atTop 0,
    ((tendsto_nat_floor_mul_atTop _ ha).comp hn).eventually_ge_atTop 2,
    hx.norm.eventually_const_lt (show 20*a < ‖v‖ by linarith only [hv.1,ha,hs]),
    hx.norm.eventually_le_const (show ‖v‖ < s by linarith only [hv.2,hs'])]
      with i hi hr hlo hhi
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hm : ⌊a*N i⌋₊ ≤ Experiment.inner (2*s) (N i) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : a ≤ 2*s/10000) hN.le)
  have hu := inner_margin (by positivity : 0 < 2*s) (hr.trans hm)
  rw [show 2*s/2=s by ring] at hu
  refine ⟨hr,(add_le_add le_rfl (Nat.mul_le_mul_left 4 hm)).trans_lt hu,
    Parallel.Cubature.contains hi hhi,?_⟩
  have hd := Parallel.scale_dist (N i) (x i) 0
  rw [show Parallel.scale (N i) 0 = 0 by ext; simp [Parallel.scale],
    dist_zero_right,dist_zero_right] at hd
  have hz := (lt_div_iff₀ hN).mp (hlo.trans_le hd)
  have hw : (⌊a*N i⌋₊:ℝ) ≤ a*N i := Nat.floor_le (by positivity)
  linarith only [hz,hw]

theorem shell_product (hn : Tendsto N (U : Filter ℕ) atTop)
    (hx : Tendsto (fun i => Parallel.scale (N i) (x i)) U (𝓝 v))
    (hv : OnShell s v) (ha : 0 < a) (hs : a ≤ s/10000)
    (hA : 0 < A) (hX : Price (U : Filter ℕ) N a 0 A X) :
    ∃ D > (0:ℝ), ∀ {B : ℝ} {Y : ℕ → Probe}, Price (U : Filter ℕ) N a 0 B Y →
      Price (U : Filter ℕ) N (2*s) 0 (D*B) (fun i => X i * moveReading (x i) (Y i)) := by
  obtain ⟨D,hD,hb⟩ := two_prices Current.bounded_twist
  refine ⟨D^2*A,by positivity,?_⟩
  intro B Y hY
  filter_upwards [hX,hY,room hn hx hv ha hs] with i hi hj hk
  simp only [pow_zero,one_mul] at hi hj ⊢
  obtain ⟨hq,hr,hc,he⟩ := hk
  have h₁ := (inBox_bounded (freeState betaChi) hi.1 hi.2.1).enlarge
    (by omega : ⌊a*N i⌋₊ ≤ ⌊2*s*N i⌋₊)
  have h₂ := ((inBox_bounded (freeState betaChi) hj.1 hj.2.1).move free_at_chi hc).enlarge
    (by omega : ⌊a*N i⌋₊+⌈s*N i⌉₊ ≤ ⌊2*s*N i⌋₊)
  refine ⟨hi.1.mul (bounded_shift hj.1 _),fun _ _ h =>
    congrArg₂ (· * ·) (h₁.dependsOn h) (h₂.dependsOn h),?_⟩
  rw [mul_assoc (D^2)]
  exact (hb _ _ _ _ hq hr hc he _ _ hi.1 hj.1 hi.2.1 hj.2.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hi.2.2 hj.2.2 (prediction_nonneg ..) hA.le)
      (by positivity))

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
