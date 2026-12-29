module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Marker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancel the common charge of two reports before summing over the
coarse cell. Both the change of multiplier and the exterior residual
are linear in the original discrepancy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C H U b b' a₀ d : ℝ} {l : ℕ} {X Y : Fin 2 → Observable}

theorem relative_charge (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hU : 0 < U) (hu : Single.Uniform ν α U) (hl : 1 ≤ l)
    (hx : VectorTest (box l) X) (hy : VectorTest (box l) Y)
    (ha : 0 < a₀) (hb : a₀ ≤ b * leg ν l) (hb' : a₀ ≤ b' * leg ν l)
    (hX : ∀ R, l ≤ R → Single.Fit ν α X l R b U)
    (hY : ∀ R, l ≤ R → Single.Fit ν α Y l R b' U)
    (hd : 0 ≤ d) (he : ∀ i, prediction (X i - Y i) l ≤ d) :
    ∃ ρ : ℝ, a₀ / U ≤ ρ ∧ |ρ-1| ≤ (U/a₀) * d ∧
      ∀ R : ℕ, l ≤ R → ∀ i, prediction (X i - ρ • Y i) R ≤
        (U + U/a₀ * U) * d * Single.price ν α l R := by
  have hf (i) := IsBoundedObservable.of_continuous (hx.continuous i)
  have hg (i) := IsBoundedObservable.of_continuous (hy.continuous i)
  have hxy : VectorTest (box l) (X - Y) := by
    rw [show X - Y = Recovery.Layer.Match.residual X Y 1 from by
      funext i σ; simp only [Recovery.Layer.Match.residual,Pi.sub_apply,one_mul]]
    exact hx.sub hy 1
  obtain ⟨c,hc⟩ := hu l hl d hd (X - Y) hxy.toColors (fun i => (hf i).sub (hg i))
    hxy.support he
  have hc' : b = b' + c := unique_charge a hH hp hl (hf 0) hX
    (fun R hr => (hY R hr).combine (hc R hr) a.free hf hg)
  have he' : c = b-b' := by linarith only [hc']
  subst c
  let ρ := b/b'
  have hl' := leg_pos a.free l
  have hv := ha.trans_le hb'
  have hv' : 0 < b' := pos_of_mul_pos_left hv hl'.le
  have hk : ρ*b' = b := div_mul_cancel₀ _ hv'.ne'
  have hw : a₀ / U ≤ ρ := by
    rw [show ρ = (b * leg ν l) / (b' * leg ν l) from
      (mul_div_mul_right _ _ hl'.ne').symm]
    rw [div_le_div_iff₀ hU hv]
    have hy' : b' * leg ν l ≤ U := by
      simpa only [abs_of_pos hv'] using (hY l le_rfl).1
    exact mul_le_mul hb hy' hv.le (ha.le.trans hb)
  have hr : |ρ-1| ≤ (U/a₀) * d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    refine (mul_le_mul_of_nonneg_left hb' (abs_nonneg (ρ-1))).trans ?_
    rw [← mul_assoc,← abs_of_pos hv',← abs_mul,sub_one_mul,hk]
    exact (hc l le_rfl).1
  refine ⟨ρ,hw,hr,fun R hR i => ?_⟩
  have hs : IsBoundedObservable (Single.spin i) := coordinate_bounded 0 i
  have ht := prediction_add_le (((hf i).sub (hg i)).sub (hs.smul (b-b')))
    (((hg i).sub (hs.smul b')).smul (1-ρ)) R
  have hz : X i - ρ • Y i =
      ((X i - Y i) - (b-b') • Single.spin i) + (1-ρ) • (Y i - b' • Single.spin i) := by
    funext σ
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (· * Single.spin i σ) hk]
  rw [hz]
  refine ht.trans ?_
  rw [prediction_smul,abs_sub_comm]
  refine (add_le_add ((hc R hR).2 i) (mul_le_mul hr ((hY R hR).2 i)
    (prediction_nonneg _ _) (mul_nonneg (div_pos hU ha).le hd))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
