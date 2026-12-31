module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Detector
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Ball

/-! One lattice step of clearance is enough to put the original detector
and its backward difference in the final exterior subspace. The norm of
the latter is the norm of the corresponding forward difference. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter QuantumFieldTheory.SpinField Synchronous
open Critical Planar.Scaling.Thermal
open Planar.Stress.Fixed.Construction.Displacement (add_mem step_mem)
open Bond (ball)

variable {ν : State} {U Y : Reading} {n k : ℕ} {C : ℝ}

theorem backward_scalar (h : Unit.Scalar Y) (z : Site) :
    Unit.Scalar (moveBy (-z) Y - Y) := by
  intro g σ
  exact congrArg₂ (· - ·) (h g (shift (-z) σ)) (h g σ)

private theorem backward_norm (ht : IsTranslationInvariant ν) (j : Fin 3) :
    ‖read ν (moveBy (-(Pi.single j 1)) Y - Y)‖ = ‖read ν (Window.diff [j] Y)‖ := by
  let z : Site := Pi.single j 1
  have hd : Window.diff [j] Y = moveBy z Y - Y := by ext; rfl
  rw [hd,← norm_move ht z,map_sub,← moveBy_add,add_neg_cancel,moveBy_zero]
  rw [read,read,map_sub,map_sub,norm_sub_rev]

private theorem remote_of_far
    (hY : DependsOn Y (ball ((2:ℝ)^k * n) : Set Site)ᶜ)
    (hy : ‖read ν Y‖ ≤ C) :
    Remote ν (Projection.row ν n U) k [] 1 Y C := by
  intro Z hz
  cases hz
  exact ⟨Projection.fixed ν U hY,hy⟩

theorem exterior (hn : 0 < n) (hY : DependsOn Y (box (2 * 2^k * n) : Set Site)ᶜ)
    (hy : ‖read ν Y‖ ≤ C) : Remote ν (Projection.row ν n U) k [] 1 Y C := by
  refine remote_of_far (hY.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr ?_))) hy
  rw [show (2:ℝ)^k * n = ((2^k * n : ℕ):ℝ) by norm_cast]
  exact (Exclusion.Wall.Response.ball_inside (Nat.mul_pos (by positivity) hn)).trans
    (Cut.box_subset (by rw [mul_assoc]; omega))

theorem exterior_difference (ht : IsTranslationInvariant ν)
    (hn : 0 < n) (hY : DependsOn Y (box (2 * 2^k * n) : Set Site)ᶜ)
    (j : Fin 3) (hy : (n:ℝ) * ‖read ν (Window.diff [j] Y)‖ ≤ C) :
    Remote ν (Projection.row ν n U) k [] 1 (moveBy (-(Pi.single j 1)) Y - Y)
      (C * (n:ℝ)⁻¹) := by
  have hbox : ball ((2:ℝ)^k * n) ⊆ box (2^k * n - 1) := by
    rw [show (2:ℝ)^k * n = ((2^k * n : ℕ):ℝ) by norm_cast]
    exact Exclusion.Wall.Response.ball_inside (Nat.mul_pos (by positivity) hn)
  refine remote_of_far ?_ ?_
  · intro σ τ he
    refine congrArg₂ (· - ·) (hY ?_) (hY ?_)
    · intro x hx
      refine he (-(Pi.single j 1) + x) fun h => hx ?_
      have h₁ := add_mem (step_mem j) (hbox h)
      change Pi.single j 1 + (-(Pi.single j 1) + x) ∈ _ at h₁
      rw [add_neg_cancel_left] at h₁
      have hn' := Nat.mul_pos (pow_pos (by decide : 0<2) k) hn
      exact Cut.box_subset (by rw [mul_assoc]; omega) h₁
    · exact fun x hx => he x fun h => hx (Cut.box_subset (by rw [mul_assoc]; omega) (hbox h))
  rw [backward_norm ht,← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact hy

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
