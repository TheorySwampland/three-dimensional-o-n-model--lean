module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Sum

/-! Averaging the endpoint prices. The dimension and position factors
are independent of the public parameters. Two applications of
Cauchy–Schwarz leave the fourth root of the mean endpoint dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Nets)
open Chain.Detector (joint)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)


section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ}

theorem sqrt_integral (hi : Integrable F μ) (hp : ∀ p, 0 ≤ F p) :
    Integrable (fun p => Real.sqrt (F p)) μ ∧
      (∫ p, Real.sqrt (F p) ∂μ) ≤ Real.sqrt (∫ p, F p ∂μ) := by
  have hs : Integrable (fun p => Real.sqrt (F p) ^ 2) μ := by
    simp only [Real.sq_sqrt (hp _)]
    exact hi
  have hm : AEStronglyMeasurable (fun p => Real.sqrt (F p)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  refine ⟨((memLp_two_iff_integrable_sq hm).mpr hs).integrable (by norm_num), ?_⟩
  have he := abs_integral_mul_le_sqrt hs
    (show Integrable (fun _ : Ω => (1 : ℝ)^2) μ from integrable_const _)
  simp only [mul_one, Real.sq_sqrt (hp _), one_pow, integral_const, probReal_univ,
    one_smul, Real.sqrt_one] at he
  exact (le_abs_self _).trans he

theorem quarter_integral (hi : Integrable F μ) (hp : ∀ p, 0 ≤ F p) :
    Integrable (fun p => Real.sqrt (Real.sqrt (F p))) μ ∧
      (∫ p, Real.sqrt (Real.sqrt (F p)) ∂μ) ≤ Real.sqrt (Real.sqrt (∫ p, F p ∂μ)) := by
  obtain ⟨hi', he⟩ := sqrt_integral hi hp
  obtain ⟨hj, hf⟩ := sqrt_integral hi' fun p => Real.sqrt_nonneg _
  exact ⟨hj, hf.trans (Real.sqrt_le_sqrt he)⟩

end

def factor (k : ℕ) (a B d C : ℝ) : ℝ :=
  4 * 216 * 50000 * 2^6 * C * span d ^ 3 * coefficient a B * count k d ^ 10

theorem sumPrice_eq (k : ℕ) (a B d h C E : ℝ) :
    let D := count k d * h⁻¹ ^ 3
    2 * D * sumPrice h a B D (span d) C E =
      factor k a B d C * h⁻¹ ^ 33 * Real.sqrt (Real.sqrt E) := by
  dsimp only [sumPrice, unitPrice, factor]
  ring

variable {N : Nets} {b : Bool} {w : Nets.Sample} {ν : Grid.Law}
    {n k : ℕ} {h A a B c d C E : ℝ} {u : Test} {R : Local.Region u}
    {W : Grid.Window} {z : Spacing → Spacing} {x y : Point 2}

theorem factor_pos (k : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hd : 0 < d) (hC : 0 < C) :
    0 < factor k a B d C := by
  have hs := span_one hd
  have hi := coefficient_pos ha hB
  have hj := count_pos k hd
  unfold factor
  positivity

theorem Endpoints.bound (hp : Endpoints N b w R ν z W A h n x y ((d+4)/h) c E)
    (s : Root.Ready R n A h) (hℓ : N.length b = n*h)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (hm : 524288 ≤ depth A h) (hw : Root.phaseIn b w)
    (hd : 0 < d) (hx' : ‖x‖ ≤ d) (hy' : ‖y‖ ≤ d)
    (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 < C)
    (hu : Chain.LocalBound (Probe.motion u) (Flux.boundary u.stream) 0 (span d) C 0)
    (hb : Probe.Bounds ν h a B (Root.markedTable N b w W ν z n h ((d+4)/h) c x y)) :
    ∃ j : Probe.Selection (Grid.Net.Index N.k ((d+4)/h) ⊕ Fin 2),
      Root.designPrice N b w R ν z W A h n x y ((d+4)/h) c a B j ≤
        factor N.k a B d C * h⁻¹ ^ 33 * Real.sqrt (Real.sqrt E) := by
  have hs : h ≤ 1 := (le_mul_of_one_le_right s.spacing.le s.depth).trans s.width
  have ht : Uniform (Root.markedTable N b w W ν z n h ((d+4)/h) c x y)
      u h a B (Probe.meanProduct ν z (mesh n) h c x y)
      (count N.k d * h⁻¹ ^ 3) (span d) C :=
    ⟨s.spacing, hs, ha, hB, mean_product hb ha hB, dimension N.hk s.spacing hs hd, span_one hd,
      marked_pos hw s.positive s.spacing hs hd hℓ hx' hy' W ν z c, hC, hu⟩
  obtain ⟨j, hj⟩ := hp.total s hℓ hx hy hm hb ht
  exact ⟨j, hj.trans_eq (sumPrice_eq ..)⟩

theorem price_bound
    (s : Root.Ready R n A h) (hℓ : N.length b = n*h)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (hm : 524288 ≤ depth A h) (hd : 0 < d) (hx' : ‖x‖ ≤ d) (hy' : ‖y‖ ≤ d)
    (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 < C)
    (hu : Chain.LocalBound (Probe.motion u) (Flux.boundary u.stream) 0 (span d) C 0)
    (hb : ∀ w, Probe.Bounds ν h a B (Root.markedTable N b w W ν z n h ((d+4)/h) c x y))
    {F G : Nets.Sample → ℝ} (hf : Integrable F Nets.law.toMeasure) (hn : ∀ w, 0 ≤ F w)
    (hg : Integrable G Nets.law.toMeasure)
    (hp : ∀ᵐ w ∂Nets.law.toMeasure, Endpoints N b w R ν z W A h n x y ((d+4)/h) c (F w))
    (hr : ∀ᵐ w ∂Nets.law.toMeasure,
      Chain.MeanAbs (joint ν (Grid.Net.Index N.k ((d+4)/h) ⊕ Fin 2)).toMeasure
        (Probe.rigidTest ν (Root.markedTable N b w W ν z n h ((d+4)/h) c x y) u
          (Probe.meanProduct ν z (mesh n) h c x y)) (G w)) :
    Root.PriceBound N b R ν z W A h n x y ((d+4)/h) c a B
      (factor N.k a B d C * h⁻¹ ^ 33 * Real.sqrt (Real.sqrt (∫ w, F w ∂Nets.law.toMeasure)) +
        ∫ w, G w ∂Nets.law.toMeasure) := by
  obtain ⟨hi, he⟩ := quarter_integral hf hn
  let K := factor N.k a B d C * h⁻¹ ^ 33
  have hK : 0 ≤ K := mul_nonneg (factor_pos _ ha hB hd hC).le
    (pow_nonneg (inv_nonneg.mpr s.spacing.le) _)
  refine ⟨fun w => K * Real.sqrt (Real.sqrt (F w)) + G w,
    (hi.const_mul K).add hg, ?_, ?_⟩
  · rw [integral_add (hi.const_mul K) hg, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he hK) le_rfl
  filter_upwards [Root.phaseIn_ae b, hp, hr] with w hw hw' hw''
  obtain ⟨j, hj⟩ := hw'.bound s hℓ hx hy hm hw hd hx' hy' ha hB hC hu (hb w)
  exact ⟨j, G w, hw'', add_le_add hj le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
