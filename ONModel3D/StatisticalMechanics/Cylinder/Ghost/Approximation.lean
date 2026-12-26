module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Law
import Mathlib.Tactic

/-! Approximation of centred visible continuous functions in the
physical probability law by the projected positive-field drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory LeeYang
open Projection (Poly ev visible outside mem_outside ev_mul ev_C evC evC_apply lift norm_lift_sq)
open FixedCenter.Large.Sign (Blind integrable_of_continuous totalL integral_mul_average blind_condition averageC average)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (action continuous_action integral_action_eq
  interaction interaction_symm interaction_nonneg)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h : ℝ} {p : Site →+ T} {ψ : Poly T N}

theorem law_norm_le (β : ℝ) (p : Site →+ T) (h : ℝ) (G : C(T → Spin N, ℝ)) :
    let S := full N β p h
    let Z := partition (action (N := N) β p h)
    (∫ σ, G σ ^ 2 ∂law N β p h) ≤
      (‖Projection.weight S‖ + 1) * ‖lift G‖ ^ 2 / Z := by
  intro S Z
  rw [law_integral]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos continuous_action).le
  rw [norm_lift_sq, ← integral_const_mul]
  refine integral_mono (Projection.integrable_weight S (G.continuous.pow 2))
    ((integrable_of_continuous (G.continuous.pow 2)).const_mul _) fun σ => ?_
  have hw : Projection.weight S σ ≤ ‖Projection.weight S‖ + 1 :=
    ((le_abs_self _).trans ((Projection.weight S).norm_coe_le_norm σ)).trans
      (le_add_of_nonneg_right zero_le_one)
  exact le_trans (mul_le_mul_of_nonneg_left hw (sq_nonneg (G σ))) (mul_comm _ _).le

theorem exists_flux_law (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hh : 0 < h)
    {G : C(T → Spin N, ℝ)} (hG : Blind 0 G) (h0 : (∫ σ, G σ ∂law N β p h) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ visible T (0 : Fin N) 0,
      (∫ σ, (G σ - fluxC 0 (full N β p h) ψ σ) ^ 2 ∂law N β p h) ≤ ε := by
  let S := full N β p h
  let Z := partition (action (N := N) β p h)
  let K := ‖Projection.weight S‖ + 1
  have hZ : 0 < Z := LeeYang.partition_pos continuous_action
  have hK : 0 < K := by positivity
  let b : Fin N := ⟨1, hN⟩
  have hb : (0:Fin N) ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hV := visible_potential N β p
  obtain ⟨s, hs⟩ := steady_action (interaction β p) (fun _ => h) hV
  have hc := coercive_action (interaction_symm β p) (interaction_nonneg hβ p) (fun _ => hh) hV
  rw [law_integral, div_eq_zero_iff] at h0
  have he := div_pos (mul_pos hε hZ) hK
  obtain ⟨ψ, hψ, hε'⟩ := exists_flux hb hs hc hG (h0.resolve_right hZ.ne') (Real.sqrt_pos.mpr he)
  refine ⟨ψ, hψ, le_trans (law_norm_le β p h (G - fluxC 0 S ψ)) ?_⟩
  rw [div_le_iff₀ hZ, mul_comm, ← le_div_iff₀ hK]
  exact (pow_le_pow_left₀ (norm_nonneg _) hε'.le 2).trans_eq (Real.sq_sqrt he.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
