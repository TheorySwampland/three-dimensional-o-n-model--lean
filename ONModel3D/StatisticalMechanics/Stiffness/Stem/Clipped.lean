module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The free distance in a finite region, clipped at a level, is a continuous
function of the amplitudes. It bounds the free distance up to the part above
the level, and its limit along the regions is below the free distance. This
makes the mean free distance upper semicontinuous, continuity/stem.md
section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {Λ : Finset Site} {a : Site → ℝ} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The distance in a region, clipped at a level. -/
def clipped (β K : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) : ℝ :=
  -Real.log (max (freeBox β Λ a x y) (Real.exp (-K)))

theorem continuous_clipped (β K : ℝ) (Λ : Finset Site) (x y : Site) :
    Continuous fun a : Site → ℝ => clipped β K Λ a x y :=
  (((continuous_freeBox β Λ x y).max continuous_const).log fun _ =>
    (lt_max_of_lt_right (Real.exp_pos _)).ne').neg

theorem clipped_mem (hK : 0 ≤ K) (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    clipped β K Λ a x y ∈ Set.Icc 0 K := by
  have h0 : 0 < max (freeBox β Λ a x y) (Real.exp (-K)) := lt_max_of_lt_right (Real.exp_pos _)
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos h0.le (max_le (freeBox_le_one β Λ a x y)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))))
  · exact neg_le.mp ((Real.le_log_iff_exp_le h0).mpr (le_max_right _ _))

/-- The free distance is below the clipped distance and its own part above the level. -/
theorem distance_le_clipped (hβ : 0 < β) (ha : IsInner a) (K : ℝ) (Λ : Finset Site) (x y : Site) :
    distance β a x y ≤ clipped β K Λ a x y + max (distance β a x y - K) 0 := by
  have h0 := free_pos hβ ha x y
  rcases le_total (distance β a x y) K with h | h
  · refine le_add_of_le_of_nonneg ?_ (le_max_right _ _)
    refine neg_le_neg (Real.log_le_log (lt_max_of_lt_right (Real.exp_pos _))
      (max_le (freeBox_le_free β Λ a x y) ?_))
    exact (Real.le_log_iff_exp_le h0).mp (neg_le.mp h)
  · have h1 : K ≤ clipped β K Λ a x y ∨ clipped β K Λ a x y ≤ K := le_total _ _
    rcases lt_or_ge (freeBox β Λ a x y) (Real.exp (-K)) with h2 | h2
    · rw [clipped, max_eq_right h2.le, Real.log_exp, neg_neg, max_eq_left (sub_nonneg.mpr h)]
      linarith only
    · have h3 : distance β a x y ≤ clipped β K Λ a x y := by
        rw [clipped, max_eq_left h2]
        exact neg_le_neg (Real.log_le_log ((Real.exp_pos _).trans_le h2) (freeBox_le_free β Λ a x y))
      exact le_add_of_le_of_nonneg h3 (le_max_right _ _)

/-- The limit of the clipped distances is below the free distance. -/
theorem tendsto_clipped (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (K : ℝ) (x y : Site) :
    Tendsto (fun n : ℕ => clipped β K (box n) a x y) atTop
      (𝓝 (-Real.log (max (free β a x y) (Real.exp (-K))))) :=
  ((((tendsto_free hβ ha x y).comp tendsto_box).max tendsto_const_nhds).log
    (lt_max_of_lt_right (Real.exp_pos _)).ne').neg

theorem integrable_clipped (β K : ℝ) (Λ : Finset Site) (p : SpinSpace N) (x y : Site) :
    Integrable (fun σ => clipped β K Λ (amplitude p σ) x y) ν.toMeasure :=
  ((continuous_clipped β K Λ x y).comp (Color.continuous_amplitude p)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Large regions give clipped distances with a mean close to the mean free distance or below. -/
theorem exists_clip (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1) (k : Fin 3)
    (n : ℕ) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : Finset Site,
      ∫ σ, clipped β K Λ (amplitude p σ) 0 (Pi.single k (n : ℤ)) ∂ν.toMeasure <
        mileage β ν p k n + δ := by
  let G (σ : SpinConfiguration N) : ℝ :=
    -Real.log (max (free β (amplitude p σ) 0 (Pi.single k (n : ℤ))) (Real.exp (-K)))
  have h1 : Tendsto (fun j : ℕ => ∫ σ, clipped β K (box j) (amplitude p σ) 0 (Pi.single k (n : ℤ))
      ∂ν.toMeasure) atTop (𝓝 (∫ σ, G σ ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun j => (integrable_clipped β K _ p _ _).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ =>
        tendsto_clipped hβ.le (Color.amplitude_nonneg p σ) K _ _)
    have h := clipped_mem hK β (box j) (amplitude p σ) 0 (Pi.single k (n : ℤ))
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have h2 : ∫ σ, G σ ∂ν.toMeasure ≤ mileage β ν p k n := by
    refine integral_mono_of_nonneg (ae_of_all _ fun σ => ?_)
      ((memLp_axis hN hβ hν hp k n).integrable one_le_two) ?_
    · exact ge_of_tendsto' (tendsto_clipped hβ.le (Color.amplitude_nonneg p σ) K 0 _) fun j =>
        (clipped_mem hK β _ _ _ _).1
    · filter_upwards [ae_inner hβ.le hν hp] with σ hσ
      exact neg_le_neg (Real.log_le_log (free_pos hβ hσ _ _) (le_max_left _ _))
  obtain ⟨j, hj⟩ := (h1.eventually_lt_const (h2.trans_lt (lt_add_of_pos_right _ hδ))).exists
  exact ⟨box j, hj⟩

/-- The mean free distance against a clipped distance, with a uniform remainder. -/
theorem mileage_le_clipped (hN : 2 ≤ N.val) (hβ : 0 < β) {D : ℝ} (hν : IsGibbsState β ν)
    (hp : ‖p‖ = 1) (k : Fin 3) (n : ℕ) (hK : 0 < K) (Λ : Finset Site)
    (hD : ∫ σ, distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ^ 2 ∂ν.toMeasure ≤ D) :
    mileage β ν p k n ≤
      ∫ σ, clipped β K Λ (amplitude p σ) 0 (Pi.single k (n : ℤ)) ∂ν.toMeasure + D / K := by
  have hL := memLp_axis hN hβ hν hp k n
  have hi : Integrable (fun σ => distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ^ 2 / K)
      ν.toMeasure := hL.integrable_sq.div_const K
  have h1 : mileage β ν p k n ≤ ∫ σ, (clipped β K Λ (amplitude p σ) 0 (Pi.single k (n : ℤ)) +
      distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ^ 2 / K) ∂ν.toMeasure := by
    refine integral_mono_ae (hL.integrable one_le_two)
      ((integrable_clipped β K Λ p _ _).add hi) ?_
    filter_upwards [ae_inner hβ.le hν hp] with σ hσ
    refine (distance_le_clipped hβ hσ K Λ _ _).trans (add_le_add_right (max_le ?_ ?_) _)
    · rw [le_div_iff₀ hK]
      nlinarith only [sq_nonneg (distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) - K), hK,
        sq_nonneg (distance β (amplitude p σ) 0 (Pi.single k (n : ℤ))), sq_nonneg K]
    · positivity
  rw [integral_add (integrable_clipped β K Λ p _ _) hi, integral_div] at h1
  exact h1.trans (add_le_add_right (div_le_div_of_nonneg_right hD hK.le) _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
