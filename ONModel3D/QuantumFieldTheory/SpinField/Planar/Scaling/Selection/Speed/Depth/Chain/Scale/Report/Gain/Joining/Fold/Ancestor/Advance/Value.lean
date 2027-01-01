module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Coefficient
public import Mathlib.Algebra.BigOperators.Pi

/-! Expand the outgoing functional on the finite alphabet of the common panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} {s d n : ℕ}

theorem rowExpansion [Fintype A] (F : Reverse.Row A s) (g : Test A s) :
    ∑ z, F (Pi.single z 1) * g z = F g := by
  have h := congrArg F (pi_eq_sum_univ' g)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact (sum_congr rfl fun z _ => mul_comm _ _).trans h.symm

def delay (F : ℕ → Reverse.Row A s) (z : Word A s) : Direction :=
  PowerSeries.mk fun k =>
    match k with
    | 0 => 0
    | j+1 => F j (Pi.single z 1)

theorem delay_zero (F : ℕ → Reverse.Row A s) (z : Word A s) :
    constantCoeff (delay F z) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,delay,coeff_mk]

theorem delay_succ (F : ℕ → Reverse.Row A s) (z : Word A s) (j : ℕ) :
    coeff (j+1) (delay F z) = F j (Pi.single z 1) := by
  rw [delay,coeff_mk]

def value (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (z : Word A s) : Direction :=
  C (R (Pi.single z 1)) + delay F z

theorem value_base (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (z : Word A s) :
    constantCoeff (value R F z) = R (Pi.single z 1) := by
  rw [value,map_add,constantCoeff_C,delay_zero,add_zero]

theorem value_succ (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) (z : Word A s) (j : ℕ) :
    coeff (j+1) (value R F z) = F j (Pi.single z 1) := by
  simp [value,delay_succ]

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
