module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Shift
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# A finite comparison of smoothed tests on a compact set

Only the observation space is compactified. The given noise law may
have unbounded support. An estimate stable under small perturbations
on the compact set becomes uniform over the report tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

theorem smooth_two (noise : ProbabilityMeasure ℝ) {v : (Fin m → ℝ) → ℝ}
    (hw : Test w 1) (hv : Test v 1) (x y : Fin m → ℝ) :
    dist (smooth noise w x) (smooth noise v y) ≤ 2 := by
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans ((add_le_add ((smooth_test noise hw).2 _)
    ((smooth_test noise hv).2 _)).trans_eq one_add_one_eq_two)

def smoothed (hn : noise.toMeasure ≪ volume) (hw : Test w 1) : (Fin m → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_, continuous_smooth hn hw⟩ 2 (smooth_two noise hw hw)

theorem uniform_smooth (hn : noise.toMeasure ≪ volume)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {d : ℝ} (hd : 0 < d) {P : ℕ → ((Fin m → ℝ) → ℝ) → Prop}
    (h : ∀ w : (Fin m → ℝ) → ℝ, Test w 1 → ∀ᶠ j in atTop,
      ∀ q, Test q 1 →
        (∀ x ∈ K, dist (smooth noise q x) (smooth noise w x) < d) → P j q) :
    ∀ᶠ j in atTop, ∀ q, Test q 1 → P j q := by
  let := isCompact_iff_compactSpace.mp hK
  let F (q : {q : (Fin m → ℝ) → ℝ // Test q 1}) : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => smooth noise q.val x.val,
       (continuous_smooth hn q.property).comp continuous_subtypeVal⟩ 2
      (fun _ _ => smooth_two noise q.property q.property _ _)
  let S := Set.range F
  have hr (f : K →ᵇ ℝ) (x : K) (hf : f ∈ S) : f x ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨q, rfl⟩ := hf
    exact abs_le.mp ((smooth_test noise q.property).2 x.val)
  have he : Equicontinuous (fun f : S => (f.val : K → ℝ)) := by
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun e he => ?_
    let g := shiftDensity (baseDensity noise m)
    have hg : Continuous (fun x : K => g x.val) :=
      (continuous_shiftDensity _).comp continuous_subtypeVal
    obtain ⟨r, hr', hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) e he
    refine ⟨r, hr', fun y hy f => ?_⟩
    obtain ⟨f, q, rfl⟩ := f
    exact (smooth_dist hn q.property x.val y.val).trans_lt ((dist_comm _ _).trans_lt (hδ hy))
  have hc := BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc S hr he
  obtain ⟨T, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hc.totallyBounded.subset subset_closure) d hd
  have hT (f) (hf : f ∈ T) : ∀ᶠ j in atTop, ∀ q, Test q 1 →
      (∀ x : K, dist (smooth noise q x.val) (f x) < d) → P j q := by
    obtain ⟨q, rfl⟩ := ht hf
    filter_upwards [h _ q.property] with j hj w hw he'
    exact hj w hw (fun x hx => he' ⟨x, hx⟩)
  filter_upwards [(eventually_all_finite hfin).mpr hT] with j hj q hq
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self (f := F) ⟨q, hq⟩))
  obtain ⟨hf, hdist⟩ := Set.mem_iUnion.mp hf
  exact hj f hf q hq fun x =>
    (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (Metric.mem_ball.mp hdist)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
