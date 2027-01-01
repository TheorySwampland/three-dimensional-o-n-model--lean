module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Couple

/-! Identify each coefficient on the combined curve with the update driving the finite recursion. -/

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

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (kernel table response)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Marginal (energySeries energy_zero)
open Marginal.Grade (ray)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

theorem stage_coeff (v : Pair A s) (f : Test A s) (z : Word A s) (d : ℕ) :
    coeff d (stage hc hp v f z) = Update.posterior hc hp s d v.1 f z :=
  (Update.posterior_coeff hc hp s d v.1 f z).symm

theorem coupled_zero (ht : K.push p = q) (v : Pair A s) (f : Test A s) :
    coeff 0 (coupled hc hp hq v f) = Update.average hp s f := by
  simp only [coupled,map_sum,add_mul,map_add,coeff_C_mul,Grade.ray,mul_assoc,
    coeff_zero_X_mul,mul_zero,add_zero,stage_coeff]
  rw [rowExpansion,← Update.response_base hc hp hq ht s v.1]
  rfl

theorem coupled_succ (v : Pair A s) (f : Test A s) (d : ℕ) :
    coeff (d+1) (coupled hc hp hq v f) =
      (Update.Power.update hc hp hq s d v).2 f := by
  simp only [coupled,map_sum,add_mul,map_add,coeff_C_mul,Grade.ray,mul_assoc,
    coeff_succ_X_mul,stage_coeff,sum_add_distrib]
  rw [rowExpansion,rowExpansion,add_comm]
  rfl

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
