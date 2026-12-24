module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convergence of functions along weakly convergent laws on a compact space.
Functions X p are near X' if one continuous function approximates both in mean.
This notion is stable under sums and bounded products, and the means converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {l : Filter ι} {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
  {X Z : ι → Ω → ℝ} {X' Z' : Ω → ℝ} {C : ℝ}

/-- The functions X p under the laws μ p and X' under ν have common continuous
approximations in mean. -/
structure Near (l : Filter ι) (μ : ι → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (X : ι → Ω → ℝ) (X' : Ω → ℝ) : Prop where
  integrable : ∀ᶠ p in l, Integrable (X p) (μ p).toMeasure
  integrable_limit : Integrable X' ν.toMeasure
  approximate : ∀ ε : ℝ, 0 < ε → ∃ Y : C(Ω, ℝ),
    (∀ᶠ p in l, ∫ σ, |X p σ - Y σ| ∂(μ p).toMeasure ≤ ε) ∧ ∫ σ, |X' σ - Y σ| ∂ν.toMeasure ≤ ε

theorem integrable_map (Y : C(Ω, ℝ)) (ρ : ProbabilityMeasure Ω) : Integrable Y ρ.toMeasure :=
  Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem tendsto_map (hμ : Tendsto μ l (𝓝 ν)) (Y : C(Ω, ℝ)) :
    Tendsto (fun p => ∫ σ, Y σ ∂(μ p).toMeasure) l (𝓝 (∫ σ, Y σ ∂ν.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (.mkOfCompact Y)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
/-- A continuous family is uniformly close to its value at one parameter. -/
theorem eventually_uniform {F : ℝ × Ω → ℝ} (hF : Continuous F) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ σ, |F (t, σ) - F (s, σ)| ≤ ε := by
  have h := (ContinuousMap.curry ⟨F, hF⟩).continuous.tendsto s
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with t ht σ
  exact (ContinuousMap.dist_apply_le_dist (f := ContinuousMap.curry ⟨F, hF⟩ t)
    (g := ContinuousMap.curry ⟨F, hF⟩ s) σ).trans ht.le

namespace Near

theorem of_continuous (Y : C(Ω, ℝ)) : Near l μ ν (fun _ => Y) Y :=
  ⟨.of_forall fun p => integrable_map Y (μ p), integrable_map Y ν, fun ε hε =>
    ⟨Y, by simpa using Eventually.of_forall fun _ => hε.le, by simpa using hε.le⟩⟩

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem congr (h : Near l μ ν X X') (hX : ∀ᶠ p in l, X p = Z p) (hX' : X' = Z') :
    Near l μ ν Z Z' := by
  subst hX'
  refine ⟨?_, h.integrable_limit, fun ε hε => ?_⟩
  · filter_upwards [h.integrable, hX] with p hp he
    rwa [← he]
  · obtain ⟨Y, h1, h2⟩ := h.approximate ε hε
    refine ⟨Y, ?_, h2⟩
    filter_upwards [h1, hX] with p hp he
    rwa [← he]

/-- The means of near functions converge. -/
theorem tendsto (hμ : Tendsto μ l (𝓝 ν)) (h : Near l μ ν X X') :
    Tendsto (fun p => ∫ σ, X p σ ∂(μ p).toMeasure) l (𝓝 (∫ σ, X' σ ∂ν.toMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨Y, h1, h2⟩ := h.approximate (ε / 4) (by positivity)
  have hd {ρ : ProbabilityMeasure Ω} {f : Ω → ℝ} (hf : Integrable f ρ.toMeasure) :
      |∫ σ, f σ ∂ρ.toMeasure - ∫ σ, Y σ ∂ρ.toMeasure| ≤ ∫ σ, |f σ - Y σ| ∂ρ.toMeasure := by
    rw [← integral_sub hf (integrable_map Y ρ)]
    exact abs_integral_le_integral_abs
  filter_upwards [h1, h.integrable, Metric.tendsto_nhds.mp (tendsto_map hμ Y) (ε / 4)
    (by positivity)] with p h3 h4 h5
  have h6 := abs_le.mp ((hd h4).trans h3)
  have h7 := abs_le.mp ((hd h.integrable_limit).trans h2)
  have h8 := abs_lt.mp h5
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

theorem add (h : Near l μ ν X X') (k : Near l μ ν Z Z') :
    Near l μ ν (fun p σ => X p σ + Z p σ) fun σ => X' σ + Z' σ := by
  refine ⟨?_, h.integrable_limit.add k.integrable_limit, fun ε hε => ?_⟩
  · filter_upwards [h.integrable, k.integrable] with p h1 h2 using h1.add h2
  obtain ⟨Y, h1, h2⟩ := h.approximate (ε / 2) (by positivity)
  obtain ⟨W, k1, k2⟩ := k.approximate (ε / 2) (by positivity)
  have hd {ρ : ProbabilityMeasure Ω} {f g : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
      (hg : Integrable g ρ.toMeasure) (hf' : ∫ σ, |f σ - Y σ| ∂ρ.toMeasure ≤ ε / 2)
      (hg' : ∫ σ, |g σ - W σ| ∂ρ.toMeasure ≤ ε / 2) :
      ∫ σ, |f σ + g σ - (Y + W) σ| ∂ρ.toMeasure ≤ ε := by
    have i1 := (hf.sub (integrable_map Y ρ)).abs
    have i2 := (hg.sub (integrable_map W ρ)).abs
    refine (integral_mono ((hf.add hg).sub (integrable_map (Y + W) ρ)).abs (i1.add i2)
      fun σ => ?_).trans ((integral_add i1 i2).trans_le ((add_le_add hf' hg').trans_eq
        (add_halves ε)))
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousMap.add_apply]
    rw [add_sub_add_comm]
    exact abs_add_le _ _
  refine ⟨Y + W, ?_, hd h.integrable_limit k.integrable_limit h2 k2⟩
  filter_upwards [h.integrable, k.integrable, h1, k1] with p a b c d using hd a b c d

/-- Products with bounded factors. -/
theorem mul (h : Near l μ ν X X') (k : Near l μ ν Z Z') (hC : 0 ≤ C)
    (hb : ∀ᶠ p in l, ∀ σ, |Z p σ| ≤ C) (hb' : ∀ σ, |Z' σ| ≤ C) :
    Near l μ ν (fun p σ => X p σ * Z p σ) fun σ => X' σ * Z' σ := by
  have hi {ρ : ProbabilityMeasure Ω} {f g : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
      (hg : Integrable g ρ.toMeasure) (hgC : ∀ σ, |g σ| ≤ C) :
      Integrable (fun σ => f σ * g σ) ρ.toMeasure :=
    hf.mul_bdd (c := C) hg.aestronglyMeasurable (.of_forall hgC)
  refine ⟨?_, hi h.integrable_limit k.integrable_limit hb', fun ε hε => ?_⟩
  · filter_upwards [h.integrable, k.integrable, hb] with p h1 h2 h3 using hi h1 h2 h3
  obtain ⟨Y, h1, h2⟩ := h.approximate (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨W, k1, k2⟩ := k.approximate (ε / (2 * (‖Y‖ + 1))) (by positivity)
  have hs {t : ℝ} (ht : 0 ≤ t) : t * (ε / (2 * (t + 1))) ≤ ε / 2 := by
    have : t * (ε / (2 * (t + 1))) = t / (t + 1) * (ε / 2) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hd {ρ : ProbabilityMeasure Ω} {f g : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
      (hg : Integrable g ρ.toMeasure) (hgC : ∀ σ, |g σ| ≤ C)
      (hf' : ∫ σ, |f σ - Y σ| ∂ρ.toMeasure ≤ ε / (2 * (C + 1)))
      (hg' : ∫ σ, |g σ - W σ| ∂ρ.toMeasure ≤ ε / (2 * (‖Y‖ + 1))) :
      ∫ σ, |f σ * g σ - (Y * W) σ| ∂ρ.toMeasure ≤ ε := by
    have i1 := ((hf.sub (integrable_map Y ρ)).abs).const_mul C
    have i2 := ((hg.sub (integrable_map W ρ)).abs).const_mul ‖Y‖
    refine (integral_mono ((hi hf hg hgC).sub (integrable_map (Y * W) ρ)).abs (i1.add i2)
      fun σ => ?_).trans ((integral_add i1 i2).trans_le ?_)
    · simp only [Pi.add_apply, Pi.sub_apply, ContinuousMap.mul_apply]
      have e : f σ * g σ - Y σ * W σ = g σ * (f σ - Y σ) + Y σ * (g σ - W σ) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul_of_nonneg_right (hgC σ) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (Y.norm_coe_le_norm σ) (abs_nonneg _)
    · rw [integral_const_mul, integral_const_mul, ← add_halves ε]
      exact add_le_add ((mul_le_mul_of_nonneg_left hf' hC).trans (hs hC))
        ((mul_le_mul_of_nonneg_left hg' (norm_nonneg Y)).trans (hs (norm_nonneg Y)))
  refine ⟨Y * W, ?_, hd h.integrable_limit k.integrable_limit hb' h2 k2⟩
  filter_upwards [h.integrable, k.integrable, hb, h1, k1] with p a b c d e using hd a b c d e

theorem mul_continuous (h : Near l μ ν X X') (Y : C(Ω, ℝ)) :
    Near l μ ν (fun p σ => X p σ * Y σ) fun σ => X' σ * Y σ :=
  h.mul (of_continuous Y) (norm_nonneg Y) (.of_forall fun _ => Y.norm_coe_le_norm)
    Y.norm_coe_le_norm

theorem sum {κ : Type*} {A : κ → ι → Ω → ℝ} {A' : κ → Ω → ℝ} (T : Finset κ)
    (h : ∀ k ∈ T, Near l μ ν (A k) (A' k)) :
    Near l μ ν (fun p σ => ∑ k ∈ T, A k p σ) fun σ => ∑ k ∈ T, A' k σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_continuous (l := l) (μ := μ) (ν := ν) (0 : C(Ω, ℝ))
  | insert k T hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k T)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Near

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
