module

public import ONModel3D.StatisticalMechanics.Lateral.Entropy
public import ONModel3D.StatisticalMechanics.Lateral.Probe
import ONModel3D.StatisticalMechanics.LayerChain.Interior
import ONModel3D.StatisticalMechanics.LayerChain.Surface
import Mathlib.Tactic.Linarith

/-! The ordinary surface bound before the subarea refinement of
os/vector/surface.md, lines 73–88, for the responses of ising-ii/lateral.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem entropy_le_area (β : ℝ) (r : ℕ) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    entropy β (box (2*r+1)) μ ν ≤ 248 * |β| * ((box (2*r+1) \ box (2*r)).card : ℝ) := by
  refine (le_abs_self _).trans ?_
  rw [entropy, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := 248 * |β| * ((box (2*r+1) \ box (2*r)).card : ℝ)) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs]
    exact LayerChain.abs_log_windowDensity_sub_le β (2*r) μ ν (fun i => σ i.val)

theorem response_area {F : C(SpinConfiguration N, ℝ)} {V : Finset Site} {K : ℝ}
    (hK : 0 ≤ K)
    (hb : ∀ μ, IsGibbsState β μ → ∀ I Λ : Finset Site, (∀ x ∈ I, move x V ⊆ Λ) →
      (∑ x ∈ I, response μ F x ^ 2) ≤ K * entropy β Λ μ ν) :
    ∃ A : ℝ, ∀ᶠ L : ℕ in atTop, ∀ μ, IsGibbsState β μ →
      (∑ x ∈ box L, response μ F x ^ 2) ≤ A * (L : ℝ)^2 := by
  refine ⟨K * (248 * |β|) * 218, ?_⟩
  filter_upwards [LayerChain.eventually_interior V, eventually_ge_atTop 1] with L hV hL μ hg
  have hcard : ((box (2*L+1) \ box (2*L)).card : ℝ) ≤ 218 * (L : ℝ)^2 := by
    rw [Finset.card_sdiff_of_subset (Pressure.box_succ _),
      Nat.cast_sub (Finset.card_le_card (Pressure.box_succ _)), Pressure.box_card, Pressure.box_card]
    push_cast
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith only [hl, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) L)]
  refine (hb μ hg _ _ hV).trans ((mul_le_mul_of_nonneg_left
    (entropy_le_area β L μ ν) hK).trans ?_)
  rw [mul_assoc K (248 * |β|) 218, mul_assoc K, mul_assoc (248 * |β|)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) hK

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
