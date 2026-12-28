module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exterior cost extends to answers on finitely many atom-free thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open Critical Critical.Interaction Filter MeasureTheory
open Stress.Fixed
open Recovery.Cell (Row)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Recovery.Limit (continuous_weight weight_nonneg locally_constant cut cut_mem cut_cont)

variable {Q : FieldLaw 2} {F : Bond.Test} {r B : ℝ} {b : ℕ → Recovery.Cut} {j : ℕ}

theorem test (F : Bond.Test) : Gap.Report.Test F ‖F‖ :=
  ⟨F.continuous.measurable, fun ω => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm ω)⟩

theorem row_test (b : ℕ → Recovery.Cut) (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    Gap.Report.Test (fun ω => u (Recovery.Cell.read b j ω)) 1 :=
  ⟨(measurable_of_finite u).comp (Recovery.Cell.measurable_read b j), fun _ => hu _⟩

private theorem continuous_cost (hc : Cost (probe Q F) r B) (Y : Bond.Test)
    (ho : Outside r Y) (hy : Gap.Report.Test Y 1) :
    (∫ ω, score F Y ω ∂Q.toMeasure) ≤ B := by
  rw [score_eq _ (test F) hy]
  have h := hc Y ho
  rw [real_inner_comm, probe_sq, probe, probe, BoundedContinuousFunction.inner_toLp] at h
  simp only [starRingEnd_apply, star_trivial] at h
  exact h

theorem record_cost (hb : Recovery.Block.Generates {x | r < radius x} Q b)
    (hc : Cost (probe Q F) r B) (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    (∫ ω, score F (fun η => u (Recovery.Cell.read b j η)) ω ∂Q.toMeasure) ≤ B := by
  let R := Recovery.Limit.weight b j
  let G := fun ω => u (Recovery.Cell.read b j ω)
  have hcG : ∀ ω, 0 < R ω → ContinuousAt G ω :=
    fun _ hw => ((locally_constant hw).fun_comp u).continuousAt
  have hG : ∀ ω, ‖G ω‖ ≤ 1 := fun _ => (Real.norm_eq_abs _).trans_le (hu _)
  have hR := weight_nonneg b j
  have hdom (n : ℕ) (ω : Field 2) : ‖cut R n ω * G ω‖ ≤ cut R n ω := by
    rw [norm_mul, Real.norm_of_nonneg (cut_mem hR n ω).1]
    exact mul_le_of_le_one_right (cut_mem hR n ω).1 (hG ω)
  have hcont (n : ℕ) : Continuous fun ω => cut R n ω * G ω := by
    have ht : Continuous (cut R n) := cut_cont (continuous_weight b j) n
    refine continuous_iff_continuousAt.mpr fun ω => ?_
    rcases (hR ω).eq_or_lt with hz | hp
    · have he : cut R n ω = 0 := by simp [cut, R, ← hz]
      change Tendsto _ (𝓝 ω) (𝓝 (cut R n ω * G ω))
      rw [he, zero_mul]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (hdom n) (he ▸ ht.tendsto ω))
    exact ht.continuousAt.mul (hcG ω hp)
  have hbound (n : ℕ) (ω : Field 2) : ‖cut R n ω * G ω‖ ≤ 1 :=
    (hdom n ω).trans (cut_mem hR n ω).2
  let Y (n : ℕ) : Bond.Test := BoundedContinuousFunction.ofNormedAddCommGroup _
    (hcont n) 1 (hbound n)
  have hY (n : ℕ) : Gap.Report.Test (Y n) 1 :=
    ⟨(Y n).continuous.measurable, fun ω => (Real.norm_eq_abs _).symm.trans_le (hbound n ω)⟩
  have ho (n : ℕ) : Outside r (Y n) := by
    intro ω η he
    have hr (k : ℕ) : ω (b k).test = η (b k).test := by
      apply he
      intro x hx
      by_contra hn
      exact (not_lt.mpr hx) ((hb.1 k).1.2 (subset_tsupport _ hn))
    have hr' : Recovery.Cell.read b j ω = Recovery.Cell.read b j η := by
      funext k
      simp only [Recovery.Cell.read, Recovery.bits, hr]
    change cut R n ω * G ω = cut R n η * G η
    simp only [cut, R, Recovery.Limit.weight, G, hr, hr']
  have ht : Tendsto (fun n => ∫ ω, score F (Y n) ω ∂Q.toMeasure) atTop
      (𝓝 (∫ ω, score F G ω ∂Q.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖F‖ + 1)
      (fun n => (score_test (test F) (hY n)).1.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => (Real.norm_eq_abs _).trans_le
        ((score_test (test F) (hY n)).2 ω)) ?_
    filter_upwards [Recovery.Block.Limit.weight_pos hb j] with ω hw
    refine tendsto_const_nhds.congr' ?_
    have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hw
    filter_upwards [hi.eventually_ge_atTop 1] with n hn
    have he : Y n ω = G ω := by
      change min 1 ((n : ℝ) * Recovery.Limit.weight b j ω) * G ω = G ω
      rw [min_eq_left hn, one_mul]
    simp only [score, he]
  exact le_of_tendsto ht (.of_forall fun n => continuous_cost hc _ (ho n) (hY n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end
