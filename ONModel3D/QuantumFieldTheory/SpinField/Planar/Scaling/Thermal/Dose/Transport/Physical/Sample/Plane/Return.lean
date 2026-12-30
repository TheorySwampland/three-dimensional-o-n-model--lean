module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A thermal forecast at height ten is obtained from a radial vector
at radius one by a fixed injective operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open Real (exp log)
open Set

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "G" => motion S h I hI

/-- The terminal vector at one, advanced by nine time units. -/
def transmit : (F).E →L[ℝ] (F).E :=
  (lift h I hI (p 9) (h.real_keeps (S.heat _ (by norm_num)))).comp ((G).terminal 1)

theorem value_transmit (x) :
    V (transmit S h I hI x) = p 9 (V ((G).terminal 1 x)) := by
  rw [transmit,ContinuousLinearMap.comp_apply,value_lift]

theorem transmit_injective : Function.Injective (transmit S h I hI) := by
  intro x y he
  apply (G).terminal_injective one_pos
  apply value_injective h I hI
  apply sub_eq_zero.mp
  refine S.heats.heat_injective (show (0:ℝ) ≤ 9 by norm_num) ?_
  rw [map_sub,← value_transmit,← value_transmit,he,sub_self]

private theorem within (j : ℕ) : exp (-(j:ℝ)) ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩

include S in
theorem value_power (j : ℕ) (x) : V (((F).heat ^ j) x) = radial J l p (exp (-(j:ℝ))) (V x) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,neg_zero,Real.exp_zero,S.heats.radial_one,pow_zero]
    rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,value_heat,ih]
    change radial J l p (exp (-1)) (radial J l p (exp (-(j:ℝ))) (V x)) = _
    rw [S.heats.radial_mul ⟨unit_mem.1,unit_mem.2.le⟩ (within j),← Real.exp_add,Nat.cast_succ]
    rw [show -1 + -(j:ℝ) = -((j:ℝ)+1) by ring]

theorem return_time (j : ℕ) (x) :
    p (10-exp (-(j:ℝ))) (V ((G).terminal (exp (-(j:ℝ))) x)) =
      V (transmit S h I hI (((F).heat ^ j) x)) := by
  have hz := S.heats.propagate (within j) one_pos (V x)
  rw [one_mul,mul_one] at hz
  rw [value_transmit,value_terminal,value_terminal,value_power S,
    show 10-exp (-(j:ℝ)) = 9 + (1-exp (-(j:ℝ))) by ring,
    S.heats.add _ _ (by norm_num) (sub_nonneg.mpr (within j).2),hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
