module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior
public import ONModel3D.StatisticalMechanics.Window
import Mathlib.Tactic.Ring

/-! Normalizing a conditional weight after dropping exterior bonds,
ising-ii/lateral.md, lines 57–73, and os/vector/bridge.md, lines 97–105.
The same bound on the logarithm applies to the weight and its partition
function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory

variable {N : ℕ+} {Λ Ω J : Finset Site}

def gateDensity (β : ℝ) (Λ Ω : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) : ℝ :=
  gated β Λ Ω σ η / ∫ ξ, gated β Λ Ω σ ξ ∂reference N Λ

theorem gateDensity_pos (β : ℝ) (Λ Ω : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) : 0 < gateDensity β Λ Ω σ η :=
  div_pos (Real.exp_pos _) (partition_pos _ _ _)

private theorem ratio_weight_le (β : ℝ) (Λ J : Finset Site) (b c : Site → SpinSpace N)
    (h : ∀ ξ : Pattern N Λ, |Real.log (weight β Λ b ξ) - Real.log (weight β Λ c ξ)| ≤
      6 * |β| * J.card) (η : Pattern N Λ) :
    weight β Λ b η / (∫ ξ, weight β Λ b ξ ∂reference N Λ) ≤
      Real.exp (12 * |β| * J.card) * (weight β Λ c η / ∫ ξ, weight β Λ c ξ ∂reference N Λ) := by
  let C := 6 * |β| * J.card
  have hw (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hl : Real.log x - Real.log y ≤ C) :
      x ≤ Real.exp C * y := by
    apply (Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) hy)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp]
    exact sub_le_iff_le_add.mp hl
  have hu : weight β Λ b η ≤ Real.exp C * weight β Λ c η :=
    hw _ _ (Real.exp_pos _) (Real.exp_pos _) (le_abs_self _ |>.trans (h η))
  have hv : (∫ ξ, weight β Λ c ξ ∂reference N Λ) ≤
      Real.exp C * ∫ ξ, weight β Λ b ξ ∂reference N Λ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_weight _ _ _) ((integrable_weight _ _ _).const_mul _) ?_
    intro ξ
    apply hw _ _ (Real.exp_pos _) (Real.exp_pos _)
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h ξ))
  rw [← mul_div_assoc, div_le_div_iff₀ (partition_pos _ _ _) (partition_pos _ _ _),
    show 12 * |β| * J.card = C + C by unfold C; ring, Real.exp_add]
  exact (mul_le_mul hu hv (partition_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq (by ac_rfl)

theorem conditional_le_gate (β : ℝ) (hΛ : Λ ⊆ Ω) (hJ : neighborhood Λ ⊆ Ω ∪ J)
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    conditionalDensity β Λ σ η ≤ Real.exp (12 * |β| * J.card) * gateDensity β Λ Ω σ η :=
  ratio_weight_le β Λ J (fun x => (σ x).val) (fun x => if x ∈ Ω then (σ x).val else 0)
    (abs_log_weight_sub_gated β hΛ hJ σ) η

theorem gate_le_conditional (β : ℝ) (hΛ : Λ ⊆ Ω) (hJ : neighborhood Λ ⊆ Ω ∪ J)
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    gateDensity β Λ Ω σ η ≤ Real.exp (12 * |β| * J.card) * conditionalDensity β Λ σ η :=
  ratio_weight_le β Λ J (fun x => if x ∈ Ω then (σ x).val else 0) (fun x => (σ x).val)
    (fun ξ => (abs_sub_comm _ _).trans_le (abs_log_weight_sub_gated β hΛ hJ σ ξ)) η

theorem gated_self (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    gated β Λ Λ σ η = weight β Λ 0 η := by
  rw [gated_eq_exp β (Finset.Subset.refl Λ),
    Finset.inter_eq_right.mpr PhaseDiagram.XY.Current.internal_subset,
    ← Prism.freeWeight_eq_exp]
  simp [Prism.freeWeight, fillRegion]

theorem windowDensity_le_free (β : ℝ) (hJ : neighborhood Λ ⊆ Λ ∪ J)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (η : Pattern N Λ) :
    windowDensity N Λ (β,μ) η ≤ Real.exp (12 * |β| * J.card) *
      (weight β Λ 0 η / ∫ ξ, weight β Λ 0 ξ ∂reference N Λ) := by
  rw [windowDensity_apply]
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => (conditionalDensity_pos β Λ σ η).le)
    (integrable_const (Real.exp (12 * |β| * J.card) *
      (weight β Λ 0 η / ∫ ξ, weight β Λ 0 ξ ∂reference N Λ))) ?_).trans_eq (by simp)
  exact ae_of_all _ fun σ => by
    simpa only [gateDensity, gated_self] using conditional_le_gate β (Finset.Subset.refl Λ) hJ σ η

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
