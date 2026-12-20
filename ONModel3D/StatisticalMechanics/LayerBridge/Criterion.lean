module

public import ONModel3D.StatisticalMechanics.LayerBridge.Difference
public import ONModel3D.StatisticalMechanics.LayerBridge.Balance
public import ONModel3D.StatisticalMechanics.LayerBridge.PressureTest
public import ONModel3D.StatisticalMechanics.LayerBridge.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite-section reverse entropy criterion in ising-ii/lateral.md,
lines 34–81. For each tolerance, fix the buffer, a tile size, and the
normal endpoints, then grow the tiled square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

open Lateral

variable {S : Finset Site}

theorem readingError_nonpos (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hm : IsGibbsState β μ) (hl : Tangent k μ)
    (hc : Tendsto (fun z : ℤ => translate (Pi.single k z) μ) cofinite (𝓝 ν))
    (hr : ReverseRate k hβ ν) (hS : ∀ x ∈ S, x k = 0)
    (a d : C(Pattern N S,ℝ)) {t : ℝ} (he : |t| ≤ 1 / (2*‖probe β k a d‖+1)) :
    readingError β k μ a d t ≤ 0 := by
  obtain ⟨C,hC,hJ⟩ := exists_grid hS
  obtain ⟨ρ,hz⟩ := exists_gibbs N 0
  apply le_of_forall_pos_le_add
  intro δ hd
  let ε := δ / (C*5)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hR⟩ := hr ε hε
  obtain ⟨b,hb⟩ := exists_small_tile k β r hε
  obtain ⟨s,m,hs,hm',hp,hq⟩ := exists_offsets hc r (continuous_total (face k b) hβ ν r)
    (mul_pos hε (area_pos k b))
  have heq : 0 + δ = C * (5 * ε) := by
    unfold ε
    field_simp
    ring
  rw [heq]
  refine balance (k := k) (K := rimFactor β r m) hC (by positivity) b ?_
  filter_upwards [(tendsto_radius b).eventually hJ,(tendsto_radius b).eventually hR]
    with n hJ' hR'
  obtain ⟨J,hf,hsub,hdis,hc'⟩ := hJ'
  have hi := pressure_test (cubeStack k (radius b n) ht hg hz) hβ
    (L := radius b n) rfl hm hl hf hsub hdis a d he s m r hs hm'
  have hu := endpoint_pair_le hβ ht hg hz hl b n r _ _ hε.le hb hp hq hR'
  refine ⟨J.card,hc',hi.trans ?_⟩
  rw [add_assoc]
  exact add_le_add le_rfl hu

theorem zero_response (hβ : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hp : IsPureGibbsState β ν)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hr : ReverseRate k hβ.le ν) (hm : IsGibbsState β μ) (hl : Tangent k μ)
    (hS : ∀ x ∈ S, x k = 0) (a d : C(Pattern N S,ℝ)) :
    response μ (probe β k a d) 0 = 0 := by
  rw [response,translate_zero]
  refine zero_of_quadratic (K := penalty β a d + 2*‖probe β k a d‖^2)
    (δ := 1 / (2*‖probe β k a d‖+1)) (by positivity) fun t he => ?_
  exact sub_nonpos.mp (readingError_nonpos hβ.le ht hg hm hl
    (hl.normal hβ hm hu hg hp) hr hS a d he)

theorem eq_of_reverseRate (hβ : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hp : IsPureGibbsState β ν)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hr : ReverseRate k hβ.le ν) (hm : IsGibbsState β μ) (hl : Tangent k μ) :
    μ = ν :=
  eq_of_tangent_probes hβ hm hu hp hl fun _ hg' ht' _ hS =>
    zero_response hβ ht hg hp hu hr hg' ht' hS

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
