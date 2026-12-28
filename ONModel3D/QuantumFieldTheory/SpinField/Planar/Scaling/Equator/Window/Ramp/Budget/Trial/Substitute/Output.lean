module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Branch
import Mathlib.Tactic.Linarith

/-! The good-input branch is estimated after conditioning on that
branch. The unrestricted output test gives a separate unnormalized
bound for the exceptional branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

namespace Prior

variable {Z X : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {G : Set Z} (p q : Prior ρ)
    [TopologicalSpace X] {k : Z → X → ℝ}

/-- The contribution of any collection of inputs to a fixed dual test. -/
private theorem test_bound (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x)
    (A : Set Z) (x : X) (u : ℝ) :
    test (∫ z in A, p.d z * k z x ∂ρ) (∫ z in A, q.d z * k z x ∂ρ) u ≤
      ∫ z in A, delta (p.d z) (q.d z) * k z x ∂ρ := by
  have hc : Continuous fun z => k z x := hk.comp (continuous_id.prodMk continuous_const)
  have hi {f : Z → ℝ} (hf : Continuous f) : Integrable f (ρ.restrict A) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (f : Prior ρ) (a : ℝ) : Integrable (fun z => f.d z * k z x * a) (ρ.restrict A) :=
    (hi (f.cont.mul hc)).mul_const _
  unfold test
  rw [← integral_mul_const, ← integral_mul_const, ← integral_add (hj p _) (hj q _)]
  apply integral_mono ((hj p _).add (hj q _)) (hi ((continuous_delta p.cont q.cont p.pos q.pos).mul hc))
  intro z
  have h := mul_le_mul_of_nonneg_right (test_le (p.pos z) (q.pos z) u) (hpos z x).le
  unfold test at h
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith only [h]

private theorem restrict_bound (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x)
    (hG : MeasurableSet G) (h : ρ G ≠ 0) (x : X) :
    delta (p.out k x) (q.out k x) ≤
      delta (p.share G * (p.given h).out k x) (q.share G * (q.given h).out k x) +
        ∫ z in Gᶜ, delta (p.d z) (q.d z) * k z x ∂ρ := by
  let u := Real.log (p.out k x) - Real.log (q.out k x)
  have hc : Continuous fun z => k z x := hk.comp (continuous_id.prodMk continuous_const)
  have hs (r : Prior ρ) : r.out k x =
      r.share G * (r.given h).out k x + ∫ z in Gᶜ, r.d z * k z x ∂ρ := by
    rw [← r.out_scale k x h]
    exact (integral_add_compl hG
      ((r.cont.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have hp := mul_pos (p.share_pos h) ((p.given h).out_pos hk hpos x)
  have hq := mul_pos (q.share_pos h) ((q.given h).out_pos hk hpos x)
  rw [← test_eq (p.out_pos hk hpos x) (q.out_pos hk hpos x)]
  change test (p.out k x) (q.out k x) u ≤ _
  have h₁ := test_le hp hq u
  have h₂ := p.test_bound q hk hpos Gᶜ x u
  rw [hs p, hs q]
  unfold test at *
  linarith only [h₁, h₂]

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [SecondCountableTopology Z]
    {μ : Measure X} [IsProbabilityMeasure μ]

omit [T2Space X] in
private theorem average {f : Z → ℝ} (hf : Continuous f)
    (hk : Continuous k.uncurry) (h₁ : ∀ z, (∫ x, k z x ∂μ) = 1) :
    Integrable (fun x => ∫ z, f z * k z x ∂ρ) μ ∧
    (∫ x, ∫ z, f z * k z x ∂ρ ∂μ) = ∫ z, f z ∂ρ := by
  have hc : Continuous (Function.uncurry fun z x => f z * k z x) :=
    (hf.comp continuous_fst).mul hk
  have hi := hc.integrable_of_hasCompactSupport (μ := ρ.prod μ) (.of_compactSpace _)
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul, h₁, mul_one]

omit [T2Space X] in
theorem out_mass (hk : Continuous k.uncurry) (h₁ : ∀ z, (∫ x, k z x ∂μ) = 1) :
    (∫ x, p.out k x ∂μ) = 1 :=
  (average p.cont hk h₁).2.trans p.mass

omit [SecondCountableTopology Z] in
private theorem integrable_output (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x) :
    Integrable (fun x => delta (p.out k x) (q.out k x)) μ :=
  (continuous_delta (p.out_continuous hk) (q.out_continuous hk) (p.out_pos hk hpos)
    (q.out_pos hk hpos)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The complete output can always be paid for by the complete input.
This also covers the case where the good input set is null. -/
theorem through (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x)
    (h₁ : ∀ z, (∫ x, k z x ∂μ) = 1) :
    divergence μ (p.out k) (q.out k) ≤ divergence ρ p.d q.d := by
  obtain ⟨hi, he⟩ := average (ρ := ρ) (continuous_delta p.cont q.cont p.pos q.pos) hk h₁
  unfold divergence
  apply le_trans _ he.le
  apply integral_mono (p.integrable_output q hk hpos) hi
  intro x
  dsimp only
  rw [← test_eq (p.out_pos hk hpos x) (q.out_pos hk hpos x)]
  simpa only [Measure.restrict_univ, out] using!
    p.test_bound q hk hpos univ x (Real.log (p.out k x) - Real.log (q.out k x))

/-- Only the good conditional output needs a channel estimate.
The complementary term involves the original input densities and their
own reference, including arbitrarily small exceptional sets. -/
theorem separate (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x)
    (h₁ : ∀ z, (∫ x, k z x ∂μ) = 1) (hG : MeasurableSet G) (h : ρ G ≠ 0) :
    divergence μ (p.out k) (q.out k) ≤
      p.share G * divergence μ ((p.given h).out k) ((q.given h).out k) +
        delta (p.share G) (q.share G) + divergence (ρ.restrict Gᶜ) p.d q.d := by
  obtain ⟨hi, he⟩ := average (ρ := ρ.restrict Gᶜ)
    (continuous_delta p.cont q.cont p.pos q.pos) hk h₁
  have hc (a : Prior ρ) : Continuous (fun x => a.share G * (a.given h).out k x) :=
    continuous_const.mul ((a.given h).out_continuous hk)
  have hp (a : Prior ρ) (x : X) : 0 < a.share G * (a.given h).out k x :=
    mul_pos (a.share_pos h) ((a.given h).out_pos hk hpos x)
  have hj := (continuous_delta (hc p) (hc q) (hp p) (hp q)).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hs := integral_scale (p.share_pos h) (q.share_pos h)
    ((p.given h).out_continuous hk) ((q.given h).out_continuous hk)
    ((p.given h).out_pos hk hpos) ((q.given h).out_pos hk hpos)
    ((p.given h).out_mass hk h₁) ((q.given h).out_mass hk h₁)
  rw [← hs]
  unfold divergence
  rw [← he, ← integral_add hj hi]
  exact integral_mono (p.integrable_output q hk hpos) (hj.add hi)
    (p.restrict_bound q hk hpos hG h)

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
