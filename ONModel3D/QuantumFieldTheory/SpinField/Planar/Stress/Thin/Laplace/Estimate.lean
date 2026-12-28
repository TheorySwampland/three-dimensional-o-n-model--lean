module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Separation

/-! # Uniform separation of two Laplace transforms in the scalar limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

open StatisticalMechanics NonGaussian
variable {s q : ℕ → ℕ}

private theorem finite_comparison {s q : ℕ} {η N D u v : ℝ}
    (h : Law.Control ν C) (hs : 1 ≤ s)
    (hf : TestBound f 0 ε M) (hg : TestBound g 0 η N)
    (hp : ∀ y, 0 ≤ f y) (hr : ∀ y, 0 ≤ g y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : 0 < q) (hε : 1 ≤ ε * q) (hη : 1 ≤ η * q)
    (hd : Separated ν.toMeasure (H ν s) (active q f) (active q g) D) :
    (∫ σ, Real.exp (u * Law.reading ν s q f σ + v * Law.reading ν s q g σ) ∂ν.toMeasure) ≤
      Real.exp (C^2 * (7^3 * ε^3 * (u*M)^2 / (q:ℝ)^2 + 7^3 * η^3 * (v*N)^2 / (q:ℝ)^2)) *
        (D * (∫ σ, Real.exp (u * Law.reading ν s q f σ) ∂ν.toMeasure) *
          ∫ σ, Real.exp (v * Law.reading ν s q g σ) ∂ν.toMeasure) := by
  simpa only [reading_eq, read_mul] using hd.exp_scaled (h.bounds _ hs)
    ((hf.weights hq hε hp).mul hu) ((hg.weights hq hη hr).mul hv)

private theorem price_tendsto (A B C : ℝ) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => Real.exp (C^2 * (A / (q n:ℝ)^2 + B / (q n:ℝ)^2))) atTop (𝓝 1) := by
  have hq' : Tendsto (fun n => (q n:ℝ)^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).atTop_pow₀ (by decide)
  have hA : Tendsto (fun n => A / (q n:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hq'
  have hB : Tendsto (fun n => B / (q n:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hq'
  simpa using ((hA.add hB).const_mul (C^2)).rexp

/-- A single ratio bound holds for all intensities, chosen independently
on the two positive tests. -/
theorem separated_exp (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hp : ∀ y, 0 ≤ f y) (hr : ∀ y, 0 ≤ g y)
    (hsep : ∃ d : ℝ, 0 < d ∧ ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ ‖x-y‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (∫ ω, Real.exp (u * ω (componentTest 0 f) + v * ω (componentTest 0 g)) ∂μ.toMeasure) ≤
        D * (∫ ω, Real.exp (u * ω (componentTest 0 f)) ∂μ.toMeasure) *
          ∫ ω, Real.exp (v * ω (componentTest 0 g)) ∂μ.toMeasure := by
  obtain ⟨d, hd, hdist⟩ := hsep
  obtain ⟨ε, M, hb⟩ := testBound_of_compact hf
  obtain ⟨η, N, hc⟩ := testBound_of_compact hg
  obtain ⟨D, hD, hpair⟩ := separation hν ht hs hq hb hd hdist
  refine ⟨D, hD, fun u v hu hv => ?_⟩
  have hfg := mixed_tendsto h hs hq hl hf hg hp hr hu hv
  have hprice := price_tendsto (7^3 * ε^3 * (u*M)^2) (7^3 * η^3 * (v*N)^2) C hq
  have hm := hprice.mul (((exp_tendsto h hs hq hl hf hp hu).const_mul D).mul
    (exp_tendsto h hs hq hl hg hr hv))
  rw [one_mul] at hm
  refine le_of_tendsto_of_tendsto hfg hm ?_
  filter_upwards [hb.large hq, hc.large hq, hpair] with n hn hn' hd' using
    finite_comparison h (hs n) hb hc hp hr hu hv hn.1 hn.2 hn'.2 hd'


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
