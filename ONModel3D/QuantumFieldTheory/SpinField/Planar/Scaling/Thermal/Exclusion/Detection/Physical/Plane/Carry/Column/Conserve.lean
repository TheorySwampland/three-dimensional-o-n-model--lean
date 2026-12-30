module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Gap

/-! The long displacement is negligible at every fixed positive
wall. Its Taylor remainder vanishes with the aperture, proving
conservation for the original microscopic central differences. -/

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
open Stress.Fixed.Construction.Displacement (InBox central)
open Stress.Fixed.Shell (mirror_smul mirror_bound_of_twist)
open scoped Classical Topology

namespace Flux

open Stress.Fixed.Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} {K : Column g}
    {N : ℕ → ℕ} {ρ ε e a b : ℝ} {π : ℕ → Location → Site}
variable {d : ℕ → ℝ}

private theorem ratio_bound {κ e δ M : ℝ} {h r n : ℕ}
    (hk : 0 < κ) (he : 0 < e) (hδ : 0 < δ) (hm : 0 < M) (hn : 0 < (n:ℝ))
    (hr : (r:ℝ) ≤ 3*e*n) (hh : δ/2*n ≤ (h:ℝ)) :
    6*Displacement.cost*((r:ℝ)/h)^2/(κ*e)*M ≤
      (6*Displacement.cost*(6/δ)^2/κ*M)*e := by
  have hh' : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
  have hc := Displacement.cost_pos
  have hl : (r:ℝ)/h ≤ 6/δ*e := by
    rw [div_le_iff₀ hh']
    refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 6/δ*e)))
    exact le_of_eq (by field_simp; norm_num)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity))
    (by positivity)) hm.le).trans_eq ?_
  field_simp

theorem Schedule.conserved (h : Schedule K N d) (hn : Tendsto N (U : Filter ℕ) atTop) :
    Thin (U : Filter ℕ) N (centralRow N (column K d)) := by
  intro δ hδ _
  obtain ⟨D,hD,hb⟩ := mirror_bound_of_twist free_at_chi Current.bounded_twist
  obtain ⟨n,hq⟩ := aperture_small (by positivity : 0 < δ/64)
  let q := aperture n
  have hq' := aperture_pos n
  change 0 < q at hq'
  change q < δ/64 at hq
  let M := D*((K.M+1)/q^3)
  obtain ⟨hk,hk',hM,_⟩ := K.templates.size
  have hm : 0 < M := by unfold M; positivity
  have hδ' : Tendsto (fun i => (⌊δ*N i⌋₊:ℝ)/N i) U (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop hδ.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hd := h.small.mono_right nhdsWithin_le_nhds
  have hz := (((h.vanishing n).const_mul D).add
    (hd.const_mul (6*Displacement.cost*(6/δ)^2/K.step*M))).const_mul 2
  rw [mul_zero,mul_zero,zero_add,mul_zero] at hz
  refine squeeze_zero' (.of_forall fun _ => mirror_nonneg ..) ?_ hz
  filter_upwards [hn.eventually_gt_atTop 0,hδ'.eventually_const_le (half_lt_self hδ),
    ((tendsto_nat_floor_mul_atTop _ hq').comp hn).eventually_gt_atTop 0,
    h.small.eventually (Ioo_mem_nhdsGT (show 0 < q/8 by positivity)),
    h.span,h.support,eventually_all.mpr (h.price n)] with i hi hj h₀ he hs ht hu
  let r := ⌊3*d i*N i⌋₊
  let w := Flux.span t (K.step*d i) i
  let z := ⌊q*N i⌋₊
  let l := ⌊δ*N i⌋₊
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hh : δ/2*N i ≤ (l:ℝ) := (le_div_iff₀ hN).mp hj
  have he' := he.1
  have hr : (r:ℝ) ≤ 3*d i*N i := Nat.floor_le (by positivity)
  have hw : w ≤ r := Nat.le_floor (hs.2.trans
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_left he'.le hk')
      (by linarith)) hN.le))
  have hr' : 0 < r := lt_of_lt_of_le
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < K.step*d i/2*N i) hs.1)) hw
  have hz' : r+r ≤ z := Nat.le_floor (by
    rw [Nat.cast_add]
    linarith only [hr,mul_lt_mul_of_pos_right he.2 hN])
  have hl : 32*z ≤ l := by
    have hp : (z:ℝ) ≤ q*N i := Nat.floor_le (by positivity)
    exact_mod_cast (show 32*(z:ℝ) ≤ l by
      linarith only [hp,hh,mul_lt_mul_of_pos_right hq hN])
  change 0 < z at h₀
  have hx (j) : InBox (freeState betaChi) r (column K d j i) :=
    inBox_bounded _ (hu j).1 (ht j)
  have hy : InBox (freeState betaChi) z (change K d i) :=
    (drift_local hx hw (K.step*d i)).enlarge hz'
  have hu' (j) : mirror (freeState betaChi) (column K d j i) (l/2) ≤ M := by
    obtain ⟨hX,hx,hp⟩ := hu j
    exact (hb _ h₀ _ hX.1 (inBox_bounded _ hX hx).memLp hx _ (by omega : 8*z < l/2)).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < q^3)).mpr hp) hD.le)
  refine (drift_bound hx hw hr' (by omega : 8*r ≤ l) (mul_pos hk he') hs.1 hu').trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hb _ h₀ _ hy.measurable hy.memLp hy.dependsOn _ (by omega : 8*z < l))
    (ratio_bound hk he' hδ hm hN hr hh)) zero_le_two

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
