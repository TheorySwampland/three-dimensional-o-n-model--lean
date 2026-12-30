module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic contraction for a replacement of a normalized table.
The coefficient is prescribed before the regularization and the auxiliary
windows. The compact approximation and the two signal tolerances can all
be chosen before the block width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair

open MeasureTheory
open Draw (Stable variation)
open UniqueCFT.Report (Law)
open Recovery.Letter.Noise (Control)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype I] [Fintype A]
    {T : (I → ℝ) → Law A} {K lo η : ℝ}

private theorem change_of_slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D U : E → Law A} {L B P R δ : ℝ}
    (hD : ∀ w, Control (fun x => (D x).mass w) L ∧
      ∀ x, ‖fderiv ℝ (fun z => (D z).mass w) x‖ ≤ L)
    (hU : ∀ w, Control (fun x => (U x).mass w) B)
    (hp : ∀ w x, ‖fderiv ℝ (fun z => (U z).mass w) x‖ ≤ P)
    (he : ∀ x, ‖x‖ ≤ R → ∀ w, ‖fderiv ℝ (fun z => (U z).mass w) x -
      fderiv ℝ (fun z => (D z).mass w) x‖ ≤ δ) :
    Change D U (P+L) R δ := by
  have eq (w x) : fderiv ℝ (error D U w) x =
      fderiv ℝ (fun z => (U z).mass w) x - fderiv ℝ (fun z => (D z).mass w) x :=
    fderiv_fun_sub ((hU w).diff x) ((hD w).1.diff x)
  refine ⟨fun w => (hU w).diff.sub (hD w).1.diff,fun w x => ?_,fun w x hx => ?_⟩
  · rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (hp w x) ((hD w).2 x))
  · rw [eq]
    exact he x hx w

theorem step (h : Stable T K) (hl : 0 < lo) (M H hi : ℝ) (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∀ J : Type, ∀ [Fintype J], ∀ {L V : ℝ}, 0 ≤ L → 0 ≤ V →
    (∀ w, Control (fun x => (table J t T x).mass w) L ∧
      ∀ x, ‖fderiv ℝ (fun z => (table J t T z).mass w) x‖ ≤ L) →
    ∃ R ε τ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < τ ∧ τ ≤ (t^2)^2 ∧
    ∀ {U : (Slot I J → ℝ) → Law A} {B : ℝ},
      (∀ w, Control (fun x => (U x).mass w) B) →
      (∀ w x, ‖fderiv ℝ (fun z => (U z).mass w) x‖ ≤ Fintype.card (Slot I J)*L) →
      (∀ x, ‖x‖ ≤ R → ∀ w, ‖fderiv ℝ (fun z => (U z).mass w) x -
        fderiv ℝ (fun z => (table J t T z).mass w) x‖ ≤ ε) →
    ∃ ξ : ℝ, 0 < ξ ∧
    ∀ {π : State} {X Y Z : Ω → Slot I J → ℝ} {a b d : ℝ},
      lo ≤ a → lo ≤ b → b ≤ hi → (a-b)^2 ≤ M*d^2 →
      Continuous X → Continuous Y → Continuous Z →
      (∫ σ, power (Z σ) ∂π.toMeasure) ≤ H →
      (∫ σ, ‖Z σ‖^4 ∂π.toMeasure) ≤ V →
      (∫ σ, (energy (Z σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2 →
      (∫ σ, ‖Y σ-Z σ‖^2 ∂π.toMeasure) ≤ τ →
      (∫ σ, ‖X σ-a • Y σ‖^2 ∂π.toMeasure) ≤ ξ*d^2 →
      (∫ σ, variation (U (X σ)) (U (b • Y σ)) ^ 2 ∂π.toMeasure) ≤ η*d^2 := by
  have h₀ : 0 < η/16 := by positivity
  obtain ⟨e,he,he'⟩ := exists_pos_mul_lt h₀ M
  obtain ⟨t₀,ht₀,hts⟩ := Radial.small K H hl he
  refine ⟨min t₀ 1,lt_min ht₀ one_pos,?_⟩
  intro t ht ht' J _ L V _ hV hD
  let D := table J t T
  let P := Fintype.card (Slot I J) * L
  obtain ⟨R,δ,hR,hδ,hpert⟩ := perturb hη hV (P+L) M hi (D := D)
    (fun w => (hD w).1.diff.continuous)
  refine ⟨R,δ,min δ ((t^2)^2),hR,hδ,lt_min hδ (by positivity),min_le_right _ _,?_⟩
  intro U B hU hp ha
  have hc : Change D U (P+L) R δ := change_of_slope hD hU hp ha
  let K' := K * ((1+t⁻¹)/t * Fintype.card (Slot I J))
  have hs : Stable D K' := stable J h ht (ht'.trans (min_le_right _ _))
  obtain ⟨ξ,hξ,hξ'⟩ := exists_pos_mul_lt h₀ (K'^2)
  refine ⟨min δ ξ,lt_min hδ hξ,?_⟩
  intro π X Y Z a b d h₁ h₂ hb hd hx hy hz hpower hv henergy htau hw
  refine hpert hc (hl.trans_le h₂) hb hd hx hy hz hv (htau.trans (min_le_left _ _))
    (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) ?_
  have hslow := Radial.slow h hl ht (hts t ht (ht'.trans (min_le_left _ _))) hz hy hpower henergy
    (htau.trans (min_le_right _ _))
  refine (Radial.pair hs hslow h₁ h₂ he.le hd hx hy
    (hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he',hξ']) (sq_nonneg d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair
end
