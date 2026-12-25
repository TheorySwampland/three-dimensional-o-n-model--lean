module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Transfer
import Mathlib.Tactic

/-! A larger set may be observed for an upper bound. By translation invariance
one can always keep the root at zero when estimating the limiting predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

theorem Projects.move_zero {F H : SpinConfiguration N → ℝ} (h : Projects ν (move y B) F H)
    (ht : IsTranslationInvariant ν) (hF : Continuous F) :
    Projects ν B (fun σ => F (shift (-y) σ)) (fun σ => H (shift (-y) σ)) := by
  refine ⟨h.continuous.comp (continuous_shift _), fun σ τ he => h.depends fun x hx => ?_,
    fun ψ hψ hB => ?_⟩
  · have hm : -y + x ∈ B := (mem_move y _).mp (by simpa using hx)
    exact he _ hm
  · have he : DependsOn (fun σ => ψ (shift y σ)) (move y B : Set Site) :=
      fun _ _ he => hB fun x hx => he _ ((mem_move y x).mpr hx)
    have hc : Continuous fun σ => ψ (shift y σ) := hψ.comp (continuous_shift _)
    have h1 := h.pairing _ hc he
    have h2 (σ : SpinConfiguration N) : shift y (shift (-y) σ) = σ := by
      funext x
      simp [shift]
    have h3 := integral_translate (-y) ν (hc.fun_mul h.continuous)
    have h4 := integral_translate (-y) ν (hc.fun_mul hF)
    rw [(translationInvariant_iff ν).mp ht] at h3 h4
    simp only [h2] at h3 h4
    exact h3.symm.trans (h1.trans h4)

theorem Response.move_zero (h : Response ν (move y B) y M G) (ht : IsTranslationInvariant ν) :
    Response ν B 0 (fun σ => M (shift (-y) σ)) (fun σ => G (shift (-y) σ)) := by
  have he (σ : SpinConfiguration N) : shift (-y) σ y = σ 0 := by simp [shift]
  have hc (a : Fin N) : Continuous fun σ : SpinConfiguration N => (σ y).val a :=
    ((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).comp (continuous_apply y)
  constructor
  · intro a
    simpa only [he] using (h.first a).move_zero ht (hc a)
  · intro a b
    simpa only [he] using (h.second a b).move_zero ht ((hc a).fun_mul (hc b))

theorem Response.continuous_direction (h : Response ν B y M G) (hδ : 0 < δ) (c : ℝ) :
    Continuous fun σ => direction δ (fun a => c * M σ a) (bare (G σ)) := by
  have hM : Continuous fun σ => fun a => c * M σ a :=
    continuous_pi fun a => continuous_const.mul (h.first a).continuous
  have hG : Continuous G := continuous_pi fun a => continuous_pi fun b => (h.second a b).continuous
  exact direction_continuous hδ hM (continuous_bare.comp hG)

theorem weight_mono (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {S : Finset Site} (hS : S ⊆ B)
    (y : Site) (k : ℕ) : weight h i j y S k ≤ weight h i j y B k := by
  let p := dyadicProjection k
  have : IsFiniteMeasure (Circle.path Prod.fst (torusTarget p) (Circle.strength h k) i j (p y) (p y)) :=
    path_finite hij _ _ _
  exact measureReal_mono (fun T hT hB => hT fun s hs => hB s (hS hs))

/-- Estimate all translates from a bound on the predictions with root zero. -/
theorem transfer_zero (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    (h0 : 0 ∉ B) {C : ℝ} (hC : ∀ M G, Response ν B 0 M G →
      ∫ σ, direction δ (fun a => c * M σ a) (bare (G σ)) ∂ν.toMeasure < C)
    (y : Site) {S : Finset Site} (hS : ∀ s ∈ S, s - y ∈ B) :
    ∀ᶠ k in atTop, (N.val - 1) / 2 * weight h i j y S k ≤ C := by
  have hy : y ∉ move y B := fun hy => h0 ((mem_move y _).mp (by simpa using hy))
  have hSB : S ⊆ move y B := fun s hs => by
    simpa using (mem_move y _).mpr (hS s hs)
  have hn : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
  have he : ∀ M G, Response ν (move y B) y M G →
      ∫ σ, direction δ (fun a => c * M σ a) (bare (G σ)) ∂ν.toMeasure < C := by
    intro M G hm
    have ht := integral_translate (-y) ν (hm.continuous_direction hδ c)
    rw [(translationInvariant_iff ν).mp h.stationary] at ht
    rw [ht]
    exact hC _ _ (hm.move_zero h.stationary)
  filter_upwards [transfer h hij hc hδ hy he] with k hk
  exact (mul_le_mul_of_nonneg_left (weight_mono h hij hSB y k)
    (div_nonneg (sub_nonneg.mpr hn) zero_le_two)).trans hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
