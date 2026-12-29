module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Frame

/-! The original angular family is controlled by the varying true
exterior prediction on each fixed compact observation domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction
open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Bond (width ball)
open Thermal.Bond.Single (vector)
open Thermal.Infrared.Moving
open Thermal.Infrared.Moving.Kelvin
open Thermal.Infrared.Correlation (tick tick_unit)
open Wall.Read (clock Far)
open Wall.Read.Word (ladder)
open Wall.Read.Word.Variable (innerWall response_pair)
open Wall.Read.Word.Start (bounded)
open Angular.Lattice (Angle Probe mean)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u t : ℕ → ℕ} {d : ℝ} {p : Ultrafilter ℕ} {n : ℕ}

theorem square_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : ∀ i, 0 < t i) (hT : Tendsto t (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*t i ≤ u i) {L : ℝ}
    (hW : ∀ᶠ r in ladder p,
      (tick r.1)^d * ‖innerWall ν (clock r.1) (u r.2) (bounded ν hS f (ht r.2))‖ ≤ L) :
    ∀ᶠ r in ladder p, ∀ Z : Angle, Far (u r.2) (clock r.1) (observable Z) →
      (evaluation ν hS f u ht d r Z)^2 ≤ L^2 * mean ν (Z*Z) := by
  filter_upwards [comparisons (f := f) (d := d) hν hS ht hT hroom,hW] with r hEq hL Z hZ
  rw [hEq Z hZ,response_pair hν hZ]
  have habs : |(tick r.1)^d * ⟪innerWall ν (clock r.1) (u r.2) (bounded ν hS f (ht r.2)),
      vector ν (observable Z)⟫_ℝ| ≤ L * ‖vector ν (observable Z)‖ := by
    have hn := Real.rpow_nonneg (tick_unit r.1).1.le d
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) hn).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hv : ‖vector ν (observable Z)‖^2 = mean ν (Z*Z) := by
    rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp]
    simp only [mean,observable,ContinuousMap.comp_apply,ContinuousMap.mul_apply,
      starRingEnd_apply,star_trivial]
    rfl
  simpa only [sq_abs,mul_pow,hv] using pow_le_pow_left₀ (abs_nonneg _) habs 2

theorem cost_bound (hA : Thermal.Length.Return.Active ν)
    {U : Set (Point 2)} (hU : IsCompact U) {α C B L : ℝ}
    (hα : 0 < α) (hu : α < 3/2)
    {E : (ℕ × ℕ) → Angle →L[ℝ] ℝ} {ξ : ℕ × ℕ → Probe} {b : ℕ × ℕ → Spacing}
    (hb : ∀ᶠ r in ladder p, Mean.Bound ν U α C B (b r) (ξ r))
    (hf : ∀ᶠ r in ladder p, ∀ y ∈ U,
      (ξ r).site y ∈ (ball (width ((clock r.1).val/8) (u r.2)) : Set Site)ᶜ)
    (hW : ∀ᶠ r in ladder p, ∀ Z : Angle, Far (u r.2) (clock r.1) (observable Z) →
      (E r Z)^2 ≤ L^2 * mean ν (Z*Z))
    (q : Fin n → Bool) :
    ∃ M : ℝ, ∀ᶠ r in ladder p,
      MemLp (fun z => E r ((ξ r).mode q z)) 2 (domain U n) ∧
      cost (domain U n) (fun z => E r ((ξ r).mode q z)) ≤ M := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  obtain ⟨J,hJ,hprice⟩ := Mean.major_pair hU hα hu C B q
  refine ⟨L^2*J,?_⟩
  filter_upwards [hb,hf,hW] with r hr hr' hWall
  have ht := hr.mem hU q
  obtain ⟨hm,hM⟩ := hprice hr hA (Mean.compares_self hA (ξ r) U (n+n))
  refine ⟨(E r).comp_memLp' ht,Response.schwarz hJ ((E r).comp_memLp' ht) hm hM ?_⟩
  apply Thermal.Infrared.Moving.schwarz ht
  · exact (Thermal.Infrared.Moving.Quadrature.inside hU n).mono fun _ hz =>
      Mean.depends _ q fun k => hr' _ (hz k)
  · exact hWall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
