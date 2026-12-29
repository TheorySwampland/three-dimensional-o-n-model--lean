module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

/-! Noisy windows in a compact collar have a uniform limiting score controlled by the true open shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open Stress.Fixed
open Planar.Recovery.Cell (Row)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Planar.Recovery.Prediction (row measurable_row)
open Planar.Recovery.Strong.Magnetic (info)
open Barrier.Limit (score_test score_eq test row_test sample_test response_test perturb)

variable {Q : FieldLaw 2} {F : Bond.Test} {r B : ℝ} {b : ℕ → Recovery.Cut} {j : ℕ}
variable {ν : State} {S : LatticeFamily} {f : RealTest} {a : ℕ → Spacing} {d : ℝ}

open Stress.Fixed.Construction.Displacement.Report
open Planar.Recovery.Block.Prediction (Sample)
variable {U : Set (Point 2)} {C : ℝ}

theorem uniform (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hb : Recovery.Block.Generates (shell r) Q b) (F : Bond.Test)
    (j : ℕ) (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ u : Row j → ℝ, (∀ x, |u x| ≤ 1) →
      (∫ σ, Barrier.Limit.score (sample ν hS f (a i) F) (u ∘ row b j S (probeUnit ν S f) (a i))
        σ ∂ν.toMeasure) ≤ ‖project r (probe Q F)‖^2 + d := by
  let e := d / 2 / (2 * ‖F‖ + 2)
  have he : 0 < e := by unfold e; positivity
  let K := Set.Icc (-1 : Row j → ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  have hk (u : Row j → ℝ) : u ∈ K ↔ ∀ x, |u x| ≤ 1 :=
    ⟨fun hu x => abs_le.mpr ⟨hu.1 x,hu.2 x⟩,fun hu =>
      ⟨fun x => (abs_le.mp (hu x)).1,fun x => (abs_le.mp (hu x)).2⟩⟩
  obtain ⟨T,ht,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded e he
  filter_upwards [(eventually_all_finite hfin).mpr fun v hv =>
    fixed hS h hb F v ((hk v).mp (ht hv)) (half_pos hd)] with i hi u hu
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hcover ((hk u).mpr hu))
  obtain ⟨hv,hdist⟩ := Set.mem_iUnion.mp hv
  have hG := response_test hS b (probeUnit ν S f) (a i) u hu
  have hH := response_test hS b (probeUnit ν S f) (a i) v ((hk v).mp (ht hv))
  refine perturb ν.toMeasure (norm_nonneg _) (sample_test ν hS f (a i) F)
    hG hH ?_ (hi v hv)
  refine (le_abs_self _).trans (Gap.Report.Test.mean ?_ ν.toMeasure)
  refine ⟨(hG.1.sub hH.1).abs,fun σ => (abs_abs _).trans_le ?_⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist u v _).trans (Metric.mem_ball.mp hdist).le

theorem sample_bound (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (ha : Tendsto a atTop atBot) (hs : Recovery.Block.Smooth.Net (shell r) ν S (probeUnit ν S f))
    (hU : IsCompact U) (hu : U ⊆ shell r) (F : Bond.Test) (m : ℕ)
    (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ W : Sample U (a i) (probeUnit ν S f (a i)) C m,
      ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        let G := W.value White.noise q
        (∫ σ, Barrier.Limit.score (sample ν hS f (a i) F) G σ ∂ν.toMeasure) ≤
          ‖project r (probe Q F)‖^2 + d := by
  let z := probeUnit ν S f
  obtain ⟨b,hb⟩ := Recovery.Block.generates (shell r) Q
  obtain ⟨e,he,hcmp⟩ := Recovery.Prediction.compare White.noise_ac m
    (by positivity : 0 < d / 2 / (2 * ‖F‖ + 2))
  obtain ⟨j,hj⟩ := (Recovery.Block.Prediction.window hS ha h hb hs hU hu hC he).exists
  filter_upwards [uniform hS h hb F j (half_pos hd),hj] with i hrow hi W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let A (x : Row j) (k : Fin m) := g k x
  let u := Gap.Report.smooth White.noise q ∘ A
  have hu' (x : Row j) : |u x| ≤ 1 := (Gap.Report.smooth_test White.noise hq).2 (A x)
  have hm : Measurable (A ∘ row b j S z (a i)) :=
    (measurable_of_finite A).comp (measurable_row hS b j z _)
  exact perturb ν.toMeasure (norm_nonneg _) (sample_test ν hS f (a i) F)
    (W.test (noise := White.noise) hq) (response_test hS b z (a i) u hu')
    (hcmp ν.toMeasure W.continuous.measurable hm hg q hq) (hrow u hu')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
