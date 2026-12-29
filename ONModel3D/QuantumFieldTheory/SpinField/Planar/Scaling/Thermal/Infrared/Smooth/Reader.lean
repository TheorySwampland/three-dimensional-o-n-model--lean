module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! On a compact set a common finite list of smoothed readings
approximates the full family of bounded tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open MeasureTheory Stress.Fixed.Gap.Report
open scoped BoundedContinuousFunction

theorem readers {m : ℕ} {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → C((Fin m → ℝ),ℝ)),
      (∀ i x, |g i x| ≤ 1) ∧ ∀ q : (Fin m → ℝ) → ℝ, Test q 1 →
        ∃ i, ∀ x ∈ K, |smooth noise q x - g i x| ≤ d := by
  classical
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
  have pick (f : T) : ∃ q, F q = f.val := ht f.property
  choose q hq using pick
  let g (i : T) : C((Fin m → ℝ),ℝ) := ⟨_,continuous_smooth hn (q i).property⟩
  refine ⟨T,hfin.fintype,g,fun i => (smooth_test noise (q i).property).2,fun w hw => ?_⟩
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self (f := F) ⟨w, hw⟩))
  obtain ⟨hf, hdist⟩ := Set.mem_iUnion.mp hf
  refine ⟨⟨f,hf⟩,fun x hx => ?_⟩
  have hh := (BoundedContinuousFunction.dist_coe_le_dist (⟨x,hx⟩ : K)).trans_lt
    (Metric.mem_ball.mp hdist)
  have heq : F (q ⟨f,hf⟩) = f := hq ⟨f,hf⟩
  rw [← heq,Real.dist_eq] at hh
  exact hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
