module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Window
import Mathlib.Tactic.Positivity

/-! Convergence for a fixed table, uniform over bounded answers by finite-dimensional compactness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open Critical Critical.Interaction Filter MeasureTheory
open Stress.Fixed
open Recovery.Cell (Row)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Recovery.Prediction (row measurable_row)

variable {Q : FieldLaw 2} {F : Bond.Test} {r B : ℝ} {b : ℕ → Recovery.Cut} {j : ℕ}
variable {ν : State} {S : LatticeFamily} {f : RealTest} {a : ℕ → Spacing} {d : ℝ}

theorem sample_test (ν : State) (hS : IsRawField S) (f : RealTest) (a : Spacing)
    (F : Bond.Test) : Gap.Report.Test (sample ν hS f a F) ‖F‖ :=
  (test F).comp (lattice_scaled hS (probeUnit ν S f) a).1

theorem response_test (hS : IsRawField S) (b : ℕ → Recovery.Cut) (z : Spacing → Spacing)
    (a : Spacing) (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    Gap.Report.Test (u ∘ row b j S z a) 1 :=
  (row_test b u hu).comp (lattice_scaled hS z a).1

theorem fixed (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hb : Recovery.Block.Generates {x | r < radius x} Q b) (hc : Cost (probe Q F) r B)
    (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) (hd : 0 < d) :
    ∀ᶠ i in atTop, (∫ σ, score (sample ν hS f (a i) F)
      (u ∘ row b j S (probeUnit ν S f) (a i)) σ ∂ν.toMeasure) ≤ B + d := by
  have ht := score_test (test F) (row_test b u hu)
  have hh := Recovery.Block.Limit.lattice_integral hS h hb (j := j) ht.1
    (fun _ hw => by
      have ha := ((Recovery.Limit.locally_constant hw).fun_comp u).continuousAt
      exact (continuousAt_const.mul (F.continuous.continuousAt.mul ha)).sub (ha.mul ha))
    (by positivity : 0 ≤ 2 * ‖F‖ + 1) (fun ω => (Real.norm_eq_abs _).trans_le (ht.2 ω))
  exact (hh.eventually_lt_const ((record_cost hb hc u hu).trans_lt
    (lt_add_of_pos_right _ hd))).mono fun _ hi => hi.le

theorem perturb {Ω : Type} [MeasurableSpace Ω] {X G H : Ω → ℝ} {C : ℝ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 ≤ C)
    (hX : Gap.Report.Test X C) (hG : Gap.Report.Test G 1) (hH : Gap.Report.Test H 1)
    (he : (∫ σ, |G σ - H σ| ∂μ) ≤ d / 2 / (2 * C + 2))
    (hh : (∫ σ, score X H σ ∂μ) ≤ B + d / 2) :
    (∫ σ, score X G σ ∂μ) ≤ B + d := by
  have hp : 0 < 2 * C + 2 := by positivity
  refine (score_le μ hX hG hH).trans ?_
  refine (add_le_add hh (mul_le_mul_of_nonneg_left he hp.le)).trans_eq ?_
  rw [mul_div_cancel₀ _ hp.ne', add_assoc, add_halves]

theorem uniform (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hb : Recovery.Block.Generates {x | r < radius x} Q b) (hc : Cost (probe Q F) r B)
    (j : ℕ) (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ u : Row j → ℝ, (∀ x, |u x| ≤ 1) →
      (∫ σ, score (sample ν hS f (a i) F) (u ∘ row b j S (probeUnit ν S f) (a i))
        σ ∂ν.toMeasure) ≤ B + d := by
  let e := d / 2 / (2 * ‖F‖ + 2)
  have he : 0 < e := by
    unfold e
    positivity
  let K := Set.Icc (-1 : Row j → ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  have hk (u : Row j → ℝ) : u ∈ K ↔ ∀ x, |u x| ≤ 1 :=
    ⟨fun hu x => abs_le.mpr ⟨hu.1 x, hu.2 x⟩, fun hu =>
      ⟨fun x => (abs_le.mp (hu x)).1, fun x => (abs_le.mp (hu x)).2⟩⟩
  obtain ⟨T, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded e he
  filter_upwards [(eventually_all_finite hfin).mpr fun v hv =>
    fixed hS h hb hc v ((hk v).mp (ht hv)) (half_pos hd)] with i hi u hu
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcover ((hk u).mpr hu))
  obtain ⟨hv, hdist⟩ := Set.mem_iUnion.mp hv
  have hG := response_test hS b (probeUnit ν S f) (a i) u hu
  have hH := response_test hS b (probeUnit ν S f) (a i) v ((hk v).mp (ht hv))
  refine perturb ν.toMeasure (norm_nonneg _) (sample_test ν hS f (a i) F)
    hG hH ?_ (hi v hv)
  have hdiff (x : Row j) : |u x - v x| ≤ e := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist u v x).trans (Metric.mem_ball.mp hdist).le
  refine (le_abs_self _).trans (Gap.Report.Test.mean ?_ ν.toMeasure)
  exact ⟨(hG.1.sub hH.1).abs, fun σ => (abs_abs _).trans_le (hdiff (row b j S (probeUnit ν S f) (a i) σ))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end
