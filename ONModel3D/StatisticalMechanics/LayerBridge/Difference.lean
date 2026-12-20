module

public import ONModel3D.StatisticalMechanics.LayerBridge.Rate
public import ONModel3D.StatisticalMechanics.LayerBridge.Local
public import ONModel3D.StatisticalMechanics.LayerBridge.Tangent
public import ONModel3D.StatisticalMechanics.LayerBridge.Offsets
import Mathlib.Tactic.Ring

/-! Uniform control of a normalized difference of endpoint costs
on tiled sections. Only local weak convergence at fixed tile size is
needed, as in ising-ii/lateral.md, lines 46–55 and 75–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_small_tile (k : Fin 3) (β : ℝ) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, 2 * (tileCost β r * rim k b) ≤ ε * (face k b).card := by
  have hl := (tendsto_rim_div_area k).const_mul (2 * tileCost β r)
  rw [mul_zero] at hl
  obtain ⟨b,hb⟩ := (hl.eventually (gt_mem_nhds he)).exists
  refine ⟨b,(div_le_iff₀ (area_pos k b)).mp ?_⟩
  rw [mul_div_assoc,mul_div_assoc,← mul_assoc]
  exact hb.le

theorem total_difference (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hm : Tangent k μ) (b m r : ℕ) {ε : ℝ}
    (hb : 2 * (tileCost β r * rim k b) ≤ ε * (face k b).card) :
    let L := radius b m
    |(total (face k L) hβ ν r μ - total (face k L) hβ ν r ν) -
      ((face k L).card:ℝ) / (face k b).card *
        (total (face k b) hβ ν r μ - total (face k b) hβ ν r ν)| ≤
      ε * (face k L).card := by
  intro L
  have ht' : Tangent k ν := fun x _ => (translationInvariant_iff _).mp ht x
  have hu := total_tile k b m hβ ht r (μ := μ) hm
  have hv := total_tile k b m hβ ht r (μ := ν) ht'
  rw [show L = radius b m by rfl,area_tile,Nat.cast_mul,
    mul_div_cancel_right₀ _ (area_pos k b).ne',mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hu hv).trans (by
    rw [← two_mul,mul_left_comm,← mul_assoc ε,mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))

theorem endpoint_pair_le (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hz : IsGibbsState 0 ρ)
    (hm : Tangent k μ) (b m r : ℕ) (p q : ℤ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : 2 * (tileCost β r * rim k b) ≤ ε * (face k b).card)
    (hp : |total (face k b) hβ ν r (translate (Pi.single k p) μ) - total (face k b) hβ ν r ν| ≤
      ε * (face k b).card)
    (hq : |total (face k b) hβ ν r (translate (Pi.single k q) μ) - total (face k b) hβ ν r ν| ≤
      ε * (face k b).card)
    (hr : reverseEntropy (face k (radius b m)) hβ ν r ≤ ε * (face k (radius b m)).card) :
    let D := cubeStack k (radius b m) ht hg hz
    endpointMean D hβ r (translate (Pi.single k p) μ) +
      endpointMean D hβ r (translate (Pi.single k q) μ) ≤
      5 * ε * (face k (radius b m)).card := by
  intro D
  let M := endpointMean D hβ r
  let U (z : ℤ) := translate (Pi.single k z) μ
  have hE (z : ℤ) := total_difference hβ ht (hm.translate (Pi.single k z)) b m r hb
  have h₀ : 2 * M ν ≤ ε * (face k (radius b m)).card :=
    (reverseEntropy_eq D hβ r).ge.trans hr
  change M (U p) + M (U q) ≤ _
  rw [show M (U p) = M (U p) - M ν + M ν by rw [sub_add_cancel],
    show M (U q) = M (U q) - M ν + M ν by rw [sub_add_cancel]]
  refine endpoints_le (area_pos k (radius b m)) (area_pos k b) he hp hq ?_ ?_
    (endpointMean_nonneg D hβ r ν) h₀
  · rw [show M (U p) - M ν = _ from endpointMean_sub D hβ r (U p)]
    exact hE p
  · rw [show M (U q) - M ν = _ from endpointMean_sub D hβ r (U q)]
    exact hE q

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
