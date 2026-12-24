module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Joint
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Avoid
import Mathlib.Tactic

/-! Open paths with a random source, continuity/predict-ward.md, lines 12–37. The
mean of the paths is the series of paths with the mean source. Paths which
avoid a set only read their source where the amplitudes on this set are kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function FixedCenter.Large.Wick

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {J : V → V → ℝ}

/-- The mean of the open paths over a compact family of sources. -/
theorem path_average {Ξ : Type*} [TopologicalSpace Ξ] [CompactSpace Ξ] [T2Space Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] (μ : Measure Ξ) [IsFiniteMeasure μ]
    {c : Ξ → W → ℝ} (hc : Continuous c) {g : (W → ℝ) → V → (V → ℝ) → ℝ}
    (hg : ∀ i, Continuous fun p : (W → ℝ) × (V → ℝ) => g p.1 i p.2) (i : V) (r : V → ℝ) :
    ∫ ξ, path J (g (c ξ)) i r ∂μ = path J (fun i r => ∫ ξ, g (c ξ) i r ∂μ) i r := by
  have hp (i : V) : Continuous fun p : (V → ℝ) × Ξ => path J (g (c p.2)) i p.1 :=
    (Color.continuous_path_parameter (J := J) hg i).comp
      (f := fun p : (V → ℝ) × Ξ => (c p.2, p.1)) ((hc.comp continuous_snd).prodMk continuous_fst)
  have hq (i : V) : Continuous fun p : (V → ℝ) × Ξ => g (c p.2) i p.1 :=
    (hg i).comp (f := fun p : (V → ℝ) × Ξ => (c p.2, p.1))
      ((hc.comp continuous_snd).prodMk continuous_fst)
  have hint {F : (V → ℝ) × Ξ → ℝ} (hF : Continuous F) : Continuous fun r => ∫ ξ, F (r, ξ) ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
      (f := fun r ξ => F (r, ξ)) hF isCompact_univ
    rwa [Measure.restrict_univ] at this
  have hi {F : (V → ℝ) × Ξ → ℝ} (hF : Continuous F) (r : V → ℝ) : Integrable (fun ξ => F (r, ξ)) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine congrFun (path_unique (J := J) (f := fun i r => ∫ ξ, path J (g (c ξ)) i r ∂μ)
    (fun i => hint (hq i)) (fun i => hint (hp i)) (fun i => funext fun r => ?_) i) r
  have hgc (ξ : Ξ) (i : V) : Continuous (g (c ξ) i) :=
    (hg i).comp (f := fun r : V → ℝ => (c ξ, r)) (continuous_const.prodMk continuous_id)
  let K (p : (V → ℝ) × Ξ) : ℝ := g (c p.2) i p.1 + ∑ x, J i x * path J (g (c p.2)) x p.1
  have hK : Continuous K := (hq i).add (continuous_finsetSum _ fun x _ => continuous_const.mul (hp x))
  have h1 (ξ : Ξ) : path J (g (c ξ)) i r = r i * ∫ t in (0:ℝ)..r i, K (update r i t, ξ) := by
    rw [congrFun (path_eq (J := J) (hgc ξ) i) r]
    rfl
  have hu : Continuous fun p : ℝ × Ξ => update r i p.1 := (continuous_line i r).comp continuous_fst
  have hl : Continuous fun p : ℝ × Ξ => K (update r i p.1, p.2) :=
    hK.comp (hu.prodMk continuous_snd)
  have h2 : ∫ ξ, (∫ t in (0:ℝ)..r i, K (update r i t, ξ)) ∂μ =
      ∫ t in (0:ℝ)..r i, ∫ ξ, K (update r i t, ξ) ∂μ := by
    refine (intervalIntegral_integral_swap ?_).symm
    have h3 : IntegrableOn (fun p : ℝ × Ξ => K (update r i p.1, p.2)) (Set.uIcc 0 (r i) ×ˢ Set.univ)
        ((volume : Measure ℝ).prod μ) :=
      hl.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)
    have h4 := h3.mono_set (Set.prod_mono (t₁ := Set.univ) Set.uIoc_subset_uIcc subset_rfl)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h4
  simp only [h1]
  rw [integral_const_mul, h2, sweep]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
  have h5 (x : V) : Integrable (fun ξ => J i x * path J (g (c ξ)) x (update r i t)) μ :=
    (hi (hp x) (update r i t)).const_mul _
  change ∫ ξ, (g (c ξ) i (update r i t) + ∑ x, J i x * path J (g (c ξ)) x (update r i t)) ∂μ = _
  rw [integral_add (hi (hq i) (update r i t)) (integrable_finsetSum _ fun x _ => h5 x),
    integral_finsetSum _ fun x _ => h5 x]
  simp only [integral_const_mul]

/-- Paths outside `S` agree if their sources agree where the amplitudes on `S` are one. -/
theorem path_congr_off {S : Set V} {g k : V → (V → ℝ) → ℝ}
    (h : ∀ x ∉ S, ∀ r : V → ℝ, (∀ z ∈ S, r z = 1) → g x r = k x r) {i : V} (hi : i ∉ S)
    {r : V → ℝ} (hr : ∀ z ∈ S, r z = 1) :
    path (Markov.off J S) g i r = path (Markov.off J S) k i r := by
  have hu {i : V} (hi : i ∉ S) {r : V → ℝ} (hr : ∀ z ∈ S, r z = 1) (t : ℝ) :
      ∀ z ∈ S, update r i t z = 1 := fun z hz => by
    rw [update_of_ne (ne_of_mem_of_not_mem hz hi), hr z hz]
  have hw (n : ℕ) : ∀ i ∉ S, ∀ r : V → ℝ, (∀ z ∈ S, r z = 1) →
      walk (Markov.off J S) g n i r = walk (Markov.off J S) k n i r := by
    induction n with
    | zero =>
      intro i hi r hr
      exact congrArg (r i * ·) (intervalIntegral.integral_congr fun t _ => h i hi _ (hu hi hr t))
    | succ n ih =>
      intro i hi r hr
      refine congrArg (r i * ·) (intervalIntegral.integral_congr fun t _ => ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · simp [Markov.off, hx]
      · rw [ih x hx _ (hu hi hr t)]
  exact tsum_congr fun n => hw n i hi r hr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
