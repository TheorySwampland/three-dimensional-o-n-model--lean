module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Shell
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Average
import Mathlib.Tactic.Ring

/-! For nonzero exterior weight, synchronize the initial signs in each
component and then sum over independent component flips. The zero-weight
case follows from the same balance identity before taking the sum. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open FixedCenter.Large
open ExternalField (Profile action)
open ShortArm.Flag (Bond axis)
open Cut (cube outer)
open Resample (put)
open ShortArm.Cross (crossing coupling)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ} {w : Profile N} {D : Finset Bond}

private theorem move_cross (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ)
    (hw : ∀ x, w x a = 0) (D : Finset Bond) (σ : Pattern N Λ) (τ : Pattern N (box r))
    (ε : ↥Λ → ℤˣ) :
    density β a w (cube z r) D (Sign.flip a (turn (cube z r) D ε) (put hi σ τ)) =
      Flag.weight β (outer Λ (cube z r)) (axis a σ) D *
        Real.exp (action β Λ w 0 (put hi σ τ) - crossing β a (cube z r) (put hi σ τ)) *
        Real.exp (crossing β a (cube z r) (Sign.flip a (turn (cube z r) D ε) (put hi σ τ))) := by
  have hb := Flip.free β a hi hw (D := D) (s := turn (cube z r) D ε)
    (fun _ => turn_in D ε) (fun _ _ => turn_eq ε) (put hi σ τ)
  rw [density,hb,marks_put]
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem balance (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (hw : ∀ x, w x a = 0)
    (hD : D ⊆ outer Λ (cube z r)) (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    sweep a (cube z r) D (density β a w (cube z r) D) (put hi σ τ) =
      Flag.weight β (outer Λ (cube z r)) (axis a σ) D *
        Real.exp (action β Λ w 0 (put hi σ τ) - crossing β a (cube z r) (put hi σ τ)) *
        Real.exp (Wire.extra a (coupling β a z r (Component.rep D) σ) τ) := by
  simp only [sweep,move_cross β a hi hw D σ τ,avg_const_mul]
  by_cases hm : Flag.weight β (outer Λ (cube z r)) (axis a σ) D = 0
  · rw [hm,zero_mul,zero_mul,zero_mul]
  obtain ⟨δ,hδ⟩ := Component.signs hD hm
  rw [← Component.avg_exp _ _ _ δ]
  refine congrArg (_ * ·) (congrArg avg (funext fun ε => congrArg Real.exp ?_))
  exact Cross.cross_eq β a hi (Component.rep D) σ τ ε δ
    (fun _ => turn_in D ε) (fun _ => turn_out D ε) hδ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
