module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Bundle
import Mathlib.Tactic.Positivity

/-! A fixed finite tuple of target windows has a fourth moment uniform
in the block width and in the free exterior used to sample it. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Stress.Fixed.Construction.Signal (variance_nonneg)
open Recovery.Letter.Bump (unit_nonneg)

variable {I J : Type} [Fintype I] [Fintype J] {ν : State}

private theorem norm_four (x : I → ℝ) : ‖x‖^4 ≤ ∑ i, x i ^ 4 := by
  by_contra! h
  have hp : 0 < ‖x‖ := lt_of_pow_lt_pow_left₀ 4 (norm_nonneg _) (by
    rw [zero_pow (by decide)]
    exact (Finset.sum_nonneg fun _ _ => by positivity).trans_lt h)
  refine (lt_irrefl ‖x‖) ((pi_norm_lt_iff hp).mpr fun i => ?_)
  refine lt_of_pow_lt_pow_left₀ 4 (norm_nonneg _) ?_
  rw [Real.norm_eq_abs,show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,← pow_mul]
  exact (Finset.single_le_sum (f := fun j => x j ^ 4) (fun _ _ => by positivity)
    (Finset.mem_univ i)).trans_lt h

theorem fourth (hν : IsFreeBoundaryState betaChi ν) (f : I → RealTest)
    (g : J → RealTest) (j : I → Fin 2) :
    ∃ V ≥ (0:ℝ), ∀ {π : State} {o i : Site} {l : ℕ},
      FreeExterior π (move (center o l i) (box l)) →
      (∫ σ, ‖Stair.total ν o l f g j i σ‖^4 ∂π.toMeasure) ≤ V := by
  obtain ⟨W,hW,hf⟩ := Stair.bound (Stair.bundle f g)
  refine ⟨Fintype.card (Slot I J) * ((2:ℕ).factorial * (W^2)^2),by positivity,?_⟩
  intro π o i l hπ
  let Z := Stair.total ν o l f g j i
  have hi (d : Slot I J) (_ : d ∈ Finset.univ) : Integrable (fun σ => Z σ d ^ 4) π.toMeasure :=
    ((Stair.continuous_field ..).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (integrable_finsetSum _ hi) (.of_forall fun σ => norm_four (Z σ))).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_card_nsmul _ _ ((2:ℕ).factorial * (W^2)^2) (fun d _ => ?_)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])
  let w := Stair.window ν l (Stair.bundle f g d)
  refine (moment_shift hν hπ w (Stair.color J j d) 2).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (variance_nonneg hν _ _)
    (Stair.variance_bound hν (zero_le_one.trans hW) ?_) 2) (Nat.cast_nonneg _)
  intro x hx
  change |Stair.window ν l (Stair.bundle f g d) x| ≤ _
  rw [Stair.window,abs_mul,abs_of_nonneg (unit_nonneg ν l zero_le_one)]
  exact mul_le_mul_of_nonneg_left (hf d l x hx) (unit_nonneg ν l zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair
end
