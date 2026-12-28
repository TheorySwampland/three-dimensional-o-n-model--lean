module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Gradient
import Mathlib.Tactic

/-! Continuity of the normalized derivative and the load. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}


omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_cross (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => cross i σ ε :=
  (continuous_const.mul (continuous_const.mul (continuous_rest i ε))).div_const _

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_reduced (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => reduced i σ ε :=
  (continuous_sample ε).sub
    (((continuous_apply i).comp Sign.continuous_axis).mul (continuous_cross i ε))

theorem continuous_raw (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => raw β p h i σ ε :=
  continuous_const.mul (continuous_source β p h i ε)

theorem continuous_direct (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ => direct β p h c i σ ε := by
  have hr := continuous_response (N := N) β p h i ε
  have ht := continuous_rest (N := N) i ε
  have hc := continuous_along (I := T) c
  unfold direct
  fun_prop

theorem continuous_f (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) :
    Continuous (fun σ => f β p h c σ i) := by
  have hH : Continuous (action (N := N) β p h) := Sign.continuous_action
  exact (continuous_mean hH (continuous_direct β p h c i)).sub
    ((by fun_prop : Continuous fun σ : T → Spin N => (σ i).val c).mul
      ((continuous_cov hH (continuous_reduced i) (continuous_weight β p h i)).add
        (continuous_cov hH (continuous_cross i) (continuous_raw β p h i))))

theorem continuous_derivative (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) :
    Continuous fun σ => derivative β p h c σ i := by
  simp_rw [derivative_eq]
  exact ((continuous_apply i).comp Sign.continuous_axis).mul (continuous_f β p h c i)

theorem continuous_load (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) :
    Continuous fun σ => Blocks.load β p h (f β p h c) σ i :=
  (Sign.continuous_field i).mul (continuous_f β p h c i)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
