module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Hilbert-space mean ergodic argument for lattice magnetization.
The invariant limit depends on the stationary law, not on a decomposition
of that law into ergodic measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Continuous bounded representatives that have the right mean under
every stationary law. The set contains the spin and all its spatial averages. -/
def meanTests (N : ℕ+) : Set C(SpinConfiguration N, SpinSpace N) :=
  {F | (∀ σ, ‖F σ‖ ≤ 1) ∧ ∀ μ : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant μ → (∫ σ, F σ ∂μ.toMeasure) = magnetization μ}

theorem meanTests_nonempty (N : ℕ+) : (meanTests N).Nonempty :=
  ⟨⟨_,continuous_spin N 0⟩, fun σ => by simp, fun _ _ => rfl⟩

theorem meanTests_convex (N : ℕ+) : Convex ℝ (meanTests N) := by
  intro F hF G hG a b ha hb hab
  constructor
  · intro σ
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha (hF.1 σ))
      (mul_le_of_le_one_right hb (hG.1 σ))).trans_eq hab
  · intro μ ht
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
    rw [integral_add, integral_smul, integral_smul, hF.2 μ ht, hG.2 μ ht, ← add_smul,hab,one_smul]
    · exact (continuous_const_smul a |>.comp F.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact (continuous_const_smul b |>.comp G.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)

theorem shift_meanTest (a : Site) {F : C(SpinConfiguration N, SpinSpace N)}
    (hF : F ∈ meanTests N) : F.comp ⟨_,continuous_shift a⟩ ∈ meanTests N := by
  refine ⟨fun σ => hF.1 (shift a σ),fun μ ht => ?_⟩
  have h := integral_map (ht a).aemeasurable F.continuous.aestronglyMeasurable
  rw [(ht a).map_eq,hF.2 μ ht] at h
  exact h.symm

/-- A minimum-norm element in a convex set is fixed by every norm-preserving
map of that set into itself. -/
private theorem fixed_of_min_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hc : Convex ℝ K) {u : H} (hu : u ∈ K)
    (hmin : ‖0 - u‖ = ⨅ w : K, ‖0 - w.val‖) {v : H} (hv : v ∈ K)
    (he : ‖v‖ = ‖u‖) : v = u := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp hmin v hv
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,he]
  linarith only [h]

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Set C(SpinConfiguration N,E)}

private theorem invariant_l2_mean (ht : IsTranslationInvariant ν)
    (hcA : Convex ℝ A) (hnA : A.Nonempty)
    (hs : ∀ a, ∀ F ∈ A, F.comp ⟨_,continuous_shift a⟩ ∈ A) :
    let L := ContinuousMap.toLp (E := E) 2 ν.toMeasure ℝ
    ∃ g ∈ closure (L '' A),
      ∀ a : Site, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ := by
  intro L
  let K := L '' A
  have hc : Convex ℝ K := hcA.linear_image L.toLinearMap
  have hn : K.Nonempty := hnA.image L
  obtain ⟨g,hg,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn.closure
    isClosed_closure.isComplete hc.closure 0
  refine ⟨g,hg,fun a => ?_⟩
  let U := Lp.compMeasurePreserving (E := E) (p := 2) (shift a) (ht a)
  have hu : Set.MapsTo U K K := by
    rintro _ ⟨F,hF,rfl⟩
    refine ⟨_,hs a F hF,?_⟩
    apply Lp.ext
    have h₁ : L (F.comp ⟨_,continuous_shift a⟩) =ᵐ[ν.toMeasure] F ∘ shift a :=
      ContinuousMap.coeFn_toLp _ _
    have h₂ : U (L F) =ᵐ[ν.toMeasure] (L F) ∘ shift a :=
      Lp.coeFn_compMeasurePreserving _ _
    have h₃ : L F =ᵐ[ν.toMeasure] F := ContinuousMap.coeFn_toLp _ _
    exact h₁.trans ((h₃.comp_tendsto (ht a).quasiMeasurePreserving.tendsto_ae).symm.trans h₂.symm)
  have hfix : U g = g := fixed_of_min_norm hc.closure hg hmin
    (hu.closure (Lp.isometry_compMeasurePreserving (ht a)).continuous hg)
    (Lp.norm_compMeasurePreserving _ _)
  have he : U g =ᵐ[ν.toMeasure] g ∘ shift a := Lp.coeFn_compMeasurePreserving _ _
  rw [hfix] at he
  exact he.symm

/-- Invariant representatives for any convex shift-stable class of tests.
This works for scalar observables as well as vector magnetization. -/
theorem exists_invariant_approximation [MeasurableSpace E] [BorelSpace E]
    (ht : IsTranslationInvariant ν) (hc : Convex ℝ A) (hn : A.Nonempty)
    (hs : ∀ a, ∀ F ∈ A, F.comp ⟨_,continuous_shift a⟩ ∈ A) :
    ∃ (g : SpinConfiguration N → E) (F : ℕ → C(SpinConfiguration N,E)),
      Measurable g ∧ (∀ n, F n ∈ A) ∧
      (∀ a : Site, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) ∧
      ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ)) := by
  obtain ⟨g,hg,hi⟩ := invariant_l2_mean ht hc hn hs
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hg
  choose F hF he using hu
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hu' (n) : u n =ᵐ[ν.toMeasure] F n := by
    rw [← he n]
    exact ContinuousMap.coeFn_toLp _ _
  refine ⟨g,F ∘ φ,(Lp.stronglyMeasurable g).measurable, fun n => hF (φ n),hi,?_⟩
  filter_upwards [hφ,ae_all_iff.mpr hu'] with σ hσ heq
  exact hσ.congr' (Eventually.of_forall fun n => heq (φ n))
end Approximation

/-- A single invariant vector observable is the almost-everywhere limit of
bounded continuous tests with the correct stationary mean. -/
theorem exists_invariant_mean (ht : IsTranslationInvariant ν) :
    ∃ (g : SpinConfiguration N → SpinSpace N) (F : ℕ → C(SpinConfiguration N, SpinSpace N)),
      Measurable g ∧ (∀ n, F n ∈ meanTests N) ∧
      (∀ a : Site, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) ∧
      ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ)) :=
  exists_invariant_approximation ht (meanTests_convex N) (meanTests_nonempty N)
    (fun a _ hF => shift_meanTest a hF)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
