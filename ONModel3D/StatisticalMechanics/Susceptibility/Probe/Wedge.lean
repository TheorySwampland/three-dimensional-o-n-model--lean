module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Mixed

/-! Global rotation removes the antisymmetric part of the derivative with
one additional source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open LayerBridge.Capacity (Changes current variation hasDerivAt_turn_coord mean_const mean_const_mul)
open ExternalField.Decay (generator_apply changes_graphAction torque)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

omit [Fintype V] in
theorem changes_wedge (x y : V) :
    Changes A.j A.i (fun _ => 1) (wedge A x y) (fun _ => 0) := by
  intro t σ
  have h (z : V) (a : Fin N) := hasDerivAt_turn_coord A.j A.i a (fun _ => 1) t σ z
  refine (((h x A.i).fun_mul (h y A.j)).fun_sub ((h x A.j).fun_mul (h y A.i))).congr_deriv ?_
  simp only [generator_apply A.ij.symm, ite_true, ite_eq_right A.ij.symm]
  ring

theorem changes_action (f : V → ℝ) :
    Changes A.j A.i (fun _ => 1) (A.action f) (projection f A.j) := by
  have h := changes_graphAction (u := A.u) (v := A.v) (J := A.J) (f := fun _ => 1)
    A.ij.symm (free A f) (A := 0) (fun _ => rfl)
  have he : (fun σ => -current A.u A.v A.J A.j A.i (fun _ => 1) σ +
      torque A.j A.i (A.w + profile A.i f) 0 (fun _ => 1) σ) = projection f A.j := by
    funext σ
    simp [current, torque, projection, profile, A.free_i]
  rw [he] at h
  exact h

theorem wedge_zero (f : V → ℝ) (x y : V) :
    mean (A.action f) (fun σ => wedge A x y σ * projection f A.j σ) = 0 := by
  have h := variation (continuous_action A f) (continuous_projection f A.j)
    (continuous_wedge A x y) continuous_const (changes_action A f) (changes_wedge A x y)
  rw [mean_const (continuous_action A f), zero_eq_neg] at h
  exact h

theorem wedge_projection (b : V → ℝ) (x y : V) {t : ℝ} (ht : 0 < t) :
    mean (A.action (t • b)) (fun σ => wedge A x y σ * projection b A.j σ) = 0 := by
  have h := wedge_zero A (t • b) x y
  have he : (fun σ => wedge A x y σ * projection (t • b) A.j σ) =
      fun σ => t * (wedge A x y σ * projection b A.j σ) := by
    funext σ
    simp only [projection, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [he, mean_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ht.ne'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
