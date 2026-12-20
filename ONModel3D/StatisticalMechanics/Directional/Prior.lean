module

public import ONModel3D.StatisticalMechanics.Directional.Split
public import Mathlib.Logic.Function.DependsOn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity and positivity of the finite spin integrals in the
site-deletion recursion, ising-ii/random.md, lines 95–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {N : ℕ+}

theorem continuous_prior {X : Type} [TopologicalSpace X] (U : Finset Site)
    {σ : X → SpinConfiguration N} (hs : Continuous σ)
    {F : X → SpinConfiguration N → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun x => prior U (σ x) (F x)) := by
  have hc : Continuous (fun p : X × Pattern N U => F p.1 (fillRegion U (σ p.1) p.2)) :=
    hf.comp (continuous_fst.prodMk ((continuous_fillRegion U).comp
      ((hs.comp continuous_fst).prodMk continuous_snd)))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := reference N U)
    (f := fun x η => F x (fillRegion U (σ x) η)) isCompact_univ hc.continuousOn
    (fun _ η _ hη => (hη (Set.mem_univ η)).elim))

theorem prior_pos (U : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hp : ∀ x, 0 < F x) :
    0 < prior U σ F := by
  have hi : Integrable (fun η => F (fillRegion U σ η)) (reference N U) :=
    (hf.comp (continuous_fill U σ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [prior, integral_pos_iff_support_of_nonneg (fun η => (hp _).le) hi,
    Set.eq_univ_of_forall (s := Function.support (fun η => F (fillRegion U σ η)))
      (fun η => (hp _).ne'), measure_univ]
  exact zero_lt_one

theorem prior_eq (U : Finset Site) (σ τ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : DependsOn F (U : Set Site)) :
    prior U σ F = prior U τ F := by
  unfold prior
  refine integral_congr_ae (ae_of_all _ fun η => hf fun x hx => ?_)
  simp only [fillRegion, dite_eq_left (show x ∈ U from hx)]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
