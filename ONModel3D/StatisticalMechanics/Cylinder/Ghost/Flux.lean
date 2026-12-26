module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Coercive
import Mathlib.Tactic

/-! Projecting the drift onto the visible coordinates replaces each
hidden factor by its normalized first moment. The projected drift has zero mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial LeeYang
open Projection (Poly ev visible outside ev_add ev_mul ev_X ev_neg ev_C ev_sum ev_sub
  evC evC_apply continuous_ev weight_apply)
open FixedCenter.Large.Sign (average averageC integral_mul_average integral_average
  reciprocal reciprocal_mul condition conditionL blind_condition Blind averageC_mul blind_ev
  hiddenPoly loadPoly height gain grad height_visible gain_visible grad_visible ev_hiddenPoly
  ev_loadPoly hidden hidden_flip flip flip_hidden switch spread)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (mass first m mass_pos first_spread)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem integral_condition (a : Fin N) (S : Poly I N) (F : C(I → Spin N, ℝ)) :
    ∫ σ, condition a S F σ * Real.exp (ev S σ) ∂prior I N =
    ∫ σ, F σ * Real.exp (ev S σ) ∂prior I N := by
  refine (integral_mul_average (blind_condition S F) (condition a S F).continuous
    (Projection.weight S).continuous).symm.trans ?_
  refine Eq.trans ?_ (integral_average (a := a) (F * Projection.weight S).continuous)
  have he : condition a S F * averageC a (Projection.weight S) =
      averageC a (F * Projection.weight S) := by
    rw [condition, mul_right_comm, reciprocal_mul, one_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => DFunLike.congr_fun he σ)

theorem fluxC_centered (a : Fin N) (S ψ : Poly I N) :
    ∫ σ, fluxC a S ψ σ * Real.exp (ev S σ) ∂prior I N = 0 := by
  rw [fluxC, integral_condition]
  simpa using integral_drift S (one_mem (visible I a a)) ψ

theorem condition_mul (S : Poly I N) {p : Poly I N} (hp : p ∈ visible I a a)
    (F : C(I → Spin N, ℝ)) :
    conditionL a S (F * evC p) = conditionL a S F * evC p := by
  change condition a S (F * evC p) = condition a S F * evC p
  rw [condition, mul_comm F, mul_assoc, averageC_mul (G := evC p) (blind_ev hp), condition]
  ring

theorem condition_visible (S : Poly I N) {p : Poly I N} (hp : p ∈ visible I a a) :
    conditionL a S (evC p) = evC p := by
  change condition a S (evC p) = _
  rw [condition, averageC_mul (G := evC p) (blind_ev hp), ← mul_assoc, mul_right_comm,
    reciprocal_mul, one_mul]

theorem condition_axis (hV : V ∈ visible I a a) (i : I) (σ : I → Spin N) :
    conditionL a (hiddenPoly a A + loadPoly a c + V) (evC (X (i, a))) σ =
      m A c (hidden a σ) i := by
  let S := hiddenPoly a A + loadPoly a c + V
  let x := hidden a σ
  have he : averageC a (evC (X (i, a)) * Projection.weight S) σ =
      first A c i x * Real.exp (ev V σ) := by
    change (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ,
      ev (X (i, a)) (flip a ε σ) * Real.exp (ev S (flip a ε σ)) = _
    have hx (ε : I → ℤˣ) : ev (X (i, a)) (flip a ε σ) = switch ε x i := by
      rw [ev_X, flip_hidden]
      rfl

    rw [first_spread, spread, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun ε _ => ?_)
    rw [hx, ev_add, ev_add, ev_hiddenPoly, ev_loadPoly,
      hidden_flip, blind_ev hV ε σ, Real.exp_add, ← mul_assoc]
  change (averageC a (Projection.weight S) σ)⁻¹ * _ = _
  rw [he, average_action hV, m]
  change (mass A c x * Real.exp (ev V σ))⁻¹ * _ = first A c i x / mass A c x
  have hm := mass_pos (A := A) (c := c) x
  field_simp

theorem flux_action (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) (σ : I → Spin N) :
    fluxC a (hiddenPoly a A + loadPoly a c + V) ψ σ =
      ev (height a c (grad ψ)) σ - ∑ j, m A c (hidden a σ) j * ev (gain a A V (grad ψ) j) σ := by
  let S := hiddenPoly a A + loadPoly a c + V
  change conditionL a S (evC (drift a S ψ)) σ = _
  rw [drift_action hs hV hψ, map_sub, map_sub, map_sum, map_sum,
    condition_visible S (height_visible (grad_visible hψ)), ContinuousMap.sub_apply,
    ContinuousMap.sum_apply, evC_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_mul, condition_mul S (gain_visible hV (grad_visible hψ) j),
    ContinuousMap.mul_apply, condition_axis hV, evC_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
