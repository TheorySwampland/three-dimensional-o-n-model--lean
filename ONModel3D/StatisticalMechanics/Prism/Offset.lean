module

public import ONModel3D.StatisticalMechanics.Prism.Adjacent
import Mathlib.Topology.Ultrafilter

/-! The two central pairs of layers and one-step translation invariance,
ising-ii/prism/bridge.md, lines 21–38. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory LayerChain
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

private theorem continuous_pair {S : Finset Site} (F G : C(Pattern N S, ℝ)) (a b : Site) :
    Continuous (fun σ => F (shiftRead S a σ) * G (shiftRead S b σ)) :=
  (F.continuous.comp (continuous_shiftRead S a)).mul
    (G.continuous.comp (continuous_shiftRead S b))

theorem translate_eq_of_center (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (h : ∀ S : Finset Site, (∀ x ∈ S, x k = 0) → ∀ F G : C(Pattern N S, ℝ),
      (∫ σ, F (shiftRead S (Pi.single k (-1)) σ) * G (shiftRead S 0 σ) ∂μ.toMeasure) =
        ∫ σ, F (shiftRead S 0 σ) * G (shiftRead S (Pi.single k 1) σ) ∂μ.toMeasure) :
    translate (Pi.single k 1) μ = μ := by
  let b : Site := Pi.single k (-1)
  have hb : (Pi.single k 1 : Site) + b = 0 := by
    rw [show b = Pi.single k (-1) from rfl, ← Pi.single_add, add_neg_cancel, Pi.single_zero]
  have he : (Pi.single k 2 : Site) + b = Pi.single k 1 := by
    rw [show b = Pi.single k (-1) from rfl, ← Pi.single_add]
    rfl
  have ht : translate (Pi.single k 1) (translate b μ) = translate b μ := by
    refine translate_eq_of_adjacent hβ (gibbs_translate hg b) k fun S hS F G => ?_
    rw [integral_translate b μ (continuous_pair F G 0 (Pi.single k 1)),
      integral_translate b μ (continuous_pair F G (Pi.single k 1) (Pi.single k 2))]
    simp only [shiftRead_shift, zero_add, hb, he]
    exact h S hS F G
  have hcancel : translate (Pi.single k 1) (translate b μ) = μ := by
    rw [translate_add, add_comm b, hb, translate_zero]
  exact (congrArg (translate (Pi.single k 1)) (hcancel.symm.trans ht)).trans hcancel

theorem translate_eq_of_center_cluster (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (hc : MapClusterPt μ atTop u)
    (h : ∀ S : Finset Site, (∀ x ∈ S, x k = 0) → ∀ F G : C(Pattern N S, ℝ),
      Tendsto (fun i =>
        (∫ σ, F (shiftRead S (Pi.single k (-1)) σ) * G (shiftRead S 0 σ) ∂(u i).toMeasure) -
        (∫ σ, F (shiftRead S 0 σ) * G (shiftRead S (Pi.single k 1) σ) ∂(u i).toMeasure))
        atTop (𝓝 0)) :
    translate (Pi.single k 1) μ = μ := by
  obtain ⟨V, hV, ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  refine translate_eq_of_center hβ hg k fun S hS F G => sub_eq_zero.mp ?_
  let T (a b : Site) : C(SpinConfiguration N, ℝ) := ⟨_, continuous_pair F G a b⟩
  have hlim (a b : Site) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (T a b)).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique
    ((hlim (Pi.single k (-1)) 0).sub (hlim 0 (Pi.single k 1)))
    ((h S hS F G).mono_left hV)

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
