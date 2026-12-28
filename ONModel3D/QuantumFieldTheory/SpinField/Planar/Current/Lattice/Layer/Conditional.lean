module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Given

/-!
# A conditional mean seen from the near side

Let S be a finite set of sites, symmetric about the plane 0 and contained in
a slab of half-width n. Let F read spins at distance at least D from that
plane. If the conditional covariance of F and its mirror image given S is at
most e in arbitrarily large free regions, then the even part of the
conditional mean of F given S is close to F for every test at height at most n.
The bound on the squared distance is n / D times the square of F, plus e.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter Stress.Fixed Stress.Fixed.Shell
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState axisReflection)
open Stiffness.Markov (overlap)
open NonGaussian (betaChi)
open Slide (Local lower upper pair raw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A X : Observable} {ε : ℝ}
  {S : Finset Site}

/-- The mirror image of a continuous observable in the plane 0. -/
def mirrored (F : C(SpinConfiguration 2, ℝ)) : C(SpinConfiguration 2, ℝ) :=
  ⟨Slide.flip 0 0 F, F.continuous.comp (continuous_pi fun x =>
    continuous_apply ((Normal.axis 0).mirror (2 * 0) x))⟩

theorem fourth_bounded (hA : IsBoundedObservable A) : IsBoundedObservable fun σ => A σ ^ 4 := by
  have h := bounded_sq (bounded_sq hA)
  simpa only [← pow_mul] using h

/-- The fourth moment of a conditional mean, from its pairing with its cube. -/
theorem fourth_le {F : Observable} (hA : IsBoundedObservable A) (hF : IsBoundedObservable F)
    (h : raw ν (fun σ => A σ ^ 3) A = raw ν (fun σ => A σ ^ 3) F) :
    (∫ σ, A σ ^ 4 ∂ν.toMeasure) ≤ ∫ σ, F σ ^ 4 ∂ν.toMeasure := by
  have i₁ := (fourth_bounded hA).integrable ν
  have i₂ := (fourth_bounded hF).integrable ν
  have hc : IsBoundedObservable fun σ => A σ ^ 3 := by
    have hq := (bounded_sq hA).mul hA
    simpa only [← pow_succ] using hq
  have e₁ : raw ν (fun σ => A σ ^ 3) A = ∫ σ, A σ ^ 4 ∂ν.toMeasure := by
    simp only [raw, ← pow_succ]
  have e₂ : raw ν (fun σ => A σ ^ 3) F ≤
      3 / 4 * (∫ σ, A σ ^ 4 ∂ν.toMeasure) + 1 / 4 * ∫ σ, F σ ^ 4 ∂ν.toMeasure := by
    unfold raw
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
    refine integral_mono ((hc.mul hF).integrable ν)
      ((i₁.const_mul _).add (i₂.const_mul _)) fun σ => ?_
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (A σ ^ 2 - F σ ^ 2), sq_nonneg (A σ * (A σ - F σ)),
      sq_nonneg (A σ ^ 2 - A σ * F σ), sq_nonneg (A σ - F σ), mul_nonneg (sq_nonneg (A σ))
        (sq_nonneg (A σ - F σ)), mul_nonneg (sq_nonneg (A σ + F σ)) (sq_nonneg (A σ - F σ))]
  linarith only [h, e₁, e₂]

theorem even_fourth (hr : IsReflectionPositiveState ν.toMeasure) (hA : IsBoundedObservable A) :
    (∫ σ, even A σ ^ 4 ∂ν.toMeasure) ≤ ∫ σ, A σ ^ 4 ∂ν.toMeasure := by
  have hB := Slide.bounded_flip hA 0 0
  have i₁ := (fourth_bounded hA).integrable ν
  have i₂ := (fourth_bounded hB).integrable ν
  have hf : (∫ σ, Slide.flip 0 0 A σ ^ 4 ∂ν.toMeasure) = ∫ σ, A σ ^ 4 ∂ν.toMeasure :=
    Construction.Transfer.invariant ((Normal.axis 0).mirror_preserving hr (2 * 0))
      (fourth_bounded hA).1
  have he : (∫ σ, even A σ ^ 4 ∂ν.toMeasure) ≤ 1 / 2 * (∫ σ, A σ ^ 4 ∂ν.toMeasure) +
      1 / 2 * ∫ σ, Slide.flip 0 0 A σ ^ 4 ∂ν.toMeasure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
    refine integral_mono ((fourth_bounded (even_bounded hA)).integrable ν)
      ((i₁.const_mul _).add (i₂.const_mul _)) fun σ => ?_
    dsimp only [Pi.add_apply, even]
    have h := (even_two.mul_right 2).convexOn_pow.2 (Set.mem_univ (A σ))
      (Set.mem_univ (Slide.flip 0 0 A σ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (A σ + Slide.flip 0 0 A σ) / 2 = 1 / 2 * A σ + 1 / 2 * Slide.flip 0 0 A σ by ring]
    exact h
  rw [hf] at he
  linarith only [he]

theorem mirror_mem (hS : ∀ x ∈ S, axisReflection 0 0 x ∈ S) {x : Site} (hx : x ∈ S) :
    (Normal.axis 0).mirror (2 * 0) x ∈ S := by
  rw [Normal.axis_mirror]
  exact hS x hx

/-- Item C4 for one finite symmetric set of observed sites. -/
theorem exists_near (hν : IsFreeBoundaryState betaChi ν) (F : C(SpinConfiguration 2, ℝ))
    {n D : ℕ} (hD : 0 < D) (hn : n ≤ D) (hF : Local (upper 0 D) F)
    (hS : ∀ x ∈ S, axisReflection 0 0 x ∈ S) (hs : ∀ x ∈ S, |x 0| ≤ n)
    (hε : ∃ᶠ Λ in atTop, (∫ σ, F σ * mirrored F σ ∂(XY.freeLaw betaChi Λ).toMeasure) -
      overlap (XY.freeLaw betaChi Λ) S F (mirrored F) ≤ ε) :
    ∃ Q : Observable, IsBoundedObservable Q ∧ DependsOn Q (S : Set Site) ∧
      (∀ σ, Q (σ ∘ axisReflection 0 0) = Q σ) ∧
      (∫ σ, Q σ ^ 4 ∂ν.toMeasure) ≤ (∫ σ, F σ ^ 4 ∂ν.toMeasure) ∧
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (lower 0 n) →
        |∫ σ, X σ * (F σ - Q σ) ∂ν.toMeasure| ≤
          √((n : ℝ) / D * (∫ σ, F σ ^ 2 ∂ν.toMeasure) + ε) * √(∫ σ, X σ ^ 2 ∂ν.toMeasure) := by
  have hr := (NonGaussian.Threshold.reflected hν).1
  obtain ⟨A, hA, hd, hm, ho⟩ := exists_mean ν S F
  have h₁ := hm A hA hd
  have hc : IsBoundedObservable fun σ => A σ ^ 3 := by
    have hq := (bounded_sq hA).mul hA
    simpa only [← pow_succ] using hq
  have h₄ := fourth_le hA hF.1 (hm _ hc fun σ τ he => congrArg (· ^ 3) (hd he))
  have hl : Tendsto (fun Λ => (∫ σ, F σ * mirrored F σ ∂(XY.freeLaw betaChi Λ).toMeasure) -
      overlap (XY.freeLaw betaChi Λ) S F (mirrored F)) atTop
      (𝓝 ((∫ σ, F σ * mirrored F σ ∂ν.toMeasure) - overlap ν S F (mirrored F))) := by
    refine Tendsto.sub ?_ (tendsto_overlap_region hν S F (mirrored F))
    have ht : Tendsto (XY.freeLaw betaChi) atTop (𝓝 ν) := by
      rw [free_unique hν NonGaussian.Threshold.free_at_chi]
      exact XY.tendsto_freeLaw NonGaussian.Threshold.betaChi_pos.le (Ω := id)
        fun S => eventually_ge_atTop S
    exact ((ProbabilityMeasure.continuous_integral_continuousMap (F * mirrored F)).tendsto _).comp ht
  have h₂ : pair ν 0 0 F F - raw ν A (Slide.flip 0 0 F) ≤ ε := by
    have h := le_of_tendsto_of_frequently hl hε
    rw [← ho] at h
    exact h
  refine ⟨even A, even_bounded hA, ?_, fun σ => ?_, (even_fourth hr hA).trans h₄,
    fun X hX hx => ?_⟩
  · intro σ τ he
    exact congrArg (· / 2) (congrArg₂ (· + ·) (hd he)
      (hd fun x hx => he _ (Finset.mem_coe.mpr (mirror_mem hS (Finset.mem_coe.mp hx)))))
  · have h := congrFun (even_flip A) σ
    rw [← h]
    refine congrArg (even A) (funext fun x => congrArg σ ?_)
    rw [Normal.axis_mirror]
    rfl
  · have h := even_distance hr hD hn hF hA
      (fun σ τ he => hd fun x hx => he x (hs x (Finset.mem_coe.mp hx))) h₁ h₂ hX hx
    rw [mul_comm] at h
    have hn' : 0 ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := integral_nonneg fun σ => sq_nonneg _
    have hq := Real.abs_le_sqrt h
    rwa [Real.sqrt_mul' _ hn'] at hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
