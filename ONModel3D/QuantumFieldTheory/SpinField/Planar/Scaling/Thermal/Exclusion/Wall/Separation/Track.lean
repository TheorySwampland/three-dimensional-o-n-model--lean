module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ApproxField

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Global

/-! Select actual exterior angular readings that realize a specified
magnetic observable and give the required value in one experiment.
The choices are made before pairing with an arbitrary changing test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}

theorem track (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hy : Integrable y Q.toMeasure)
    {T : ι → Reading → ℝ} {r : ℝ}
    (ha : ∀ ε > (0:ℝ), ∃ G : Decision (Exterior.Window V),
      (∫ ω, |y ω - exteriorTest G ω| ∂Q.toMeasure) < ε ∧
      ∀ᶠ i in l, |T i (outside h G (j i)) - r| < ε) :
    ∃ X : ι → Reading, (∀ i, Valid (X i)) ∧
      (∀ i, DependsOn (X i) (location (Window.mesh h (j i)) ⁻¹' V)) ∧
      RealizesField h l j X y ∧ Tendsto (fun i => T i (X i)) l (𝓝 r) := by
  let d := fun n : ℕ => (1:ℝ)/(n+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hg ht using fun n => ha (d n) (by unfold d; positivity)
  let F := fun n => exteriorTest (G n)
  let X := fun i n => outside h (G n) (j i)
  have hh (n k) : (∫ ω, |F n ω - F k ω| ∂Q.toMeasure) < d n + d k := by
    have hu := ((F n).integrable Q.toMeasure).sub' hy
    have hv := hy.sub' ((F k).integrable Q.toMeasure)
    refine lt_of_le_of_lt (integral_mono
      (((F n).integrable Q.toMeasure).sub ((F k).integrable _)).abs
      (hu.abs.add hv.abs) (fun ω => abs_sub_le _ (y ω) _)) ?_
    rw [integral_add' hu.abs hv.abs]
    simp_rw [abs_sub_comm (F n _) (y _)]
    exact add_lt_add (hg n) (hg k)
  let P := fun i n => |T i (X i n) - r| < d n ∧
    ∀ k ∈ Finset.range n, loss vacuum (X i n) (X i k) < d n + d k
  have hp (n) : ∀ᶠ i in l, P i n := by
    refine (ht n).and ((eventually_all_finite (Finset.range n).finite_toSet).mpr fun k _ => ?_)
    exact (field_limit h hν hS hj (gap (F n) (F k))).eventually_lt_const (hh n k)
  let N := fun i => Nat.findGreatest (P i) (j i)
  have hn : Tendsto N l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hp n,hj.eventually_ge_atTop n] with i hi hi'
    exact Nat.le_findGreatest (P := P i) hi' hi
  have he : ∀ᶠ i in l, P i (N i) := (hp 0).mono fun i hi =>
    Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi
  refine ⟨fun i => X i (N i),fun _ => outside_valid h hS _ _,fun _ => outside_scope h hS _ _,
    ?_,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · intro ε hε
    obtain ⟨k,hk⟩ := (hd.eventually_lt_const (half_pos hε)).exists
    refine ⟨F k,fun _ => (G k).bound _,?_,?_⟩
    · simp_rw [abs_sub_comm (F k _) (y _)]
      exact (hg k).trans (hk.trans (half_lt_self hε))
    filter_upwards [he,hn.eventually_gt_atTop k,(hd.comp hn).eventually_lt_const (half_pos hε)]
      with i hi hi' hu
    exact (hi.2 k (Finset.mem_range.mpr hi')).trans ((add_lt_add hu hk).trans_eq (add_halves ε))
  filter_upwards [he,(hd.comp hn).eventually_lt_const hε] with i hi hi'
  rw [Real.dist_eq]
  exact hi.1.trans hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
