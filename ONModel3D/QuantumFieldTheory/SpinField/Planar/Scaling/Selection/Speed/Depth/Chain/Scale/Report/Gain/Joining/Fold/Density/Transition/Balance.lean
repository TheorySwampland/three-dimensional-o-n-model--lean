module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Result
import Mathlib.Tactic.Ring

/-! The variation of the centered marked sum is the sum of the two reverse-reading errors and the residual posterior terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition

open Finset
open PowerSeries (coeff)
open WordJet (Direction)
open scoped Classical

variable {Ω : Type} {k : ℕ}

def centered (t b a v : Direction) := t - (b - a*v)

def bill (dt dp dv dg dc dh ds a v g : Direction) :=
  dt - dp + dv*a + dg*v + dc - dh + ds*g

def residual (X Y : Ω → Direction) (z : Direction) : Ω → Direction :=
  X - (fun y => Y y + z)

theorem balance (L : (Ω → Direction) →ₗ[Direction] Direction)
    (t u a b v : Direction) (g f X Y C : Ω → Direction) (z : Direction) :
    centered t b a v - centered u (L (Y*g)) (L g) (L Y) =
      bill (t - (u + L C)) (b - L f) (v - L X) (a - L g)
        (L (C - (f - g*X))) (L (residual X Y z * g)) (L (residual X Y z)) a
        (L X) (L g) + (L (fun _ => z) - z)*L g := by
  have hm : residual X Y z * g = g*X - (Y*g + z • g) := by
    funext x
    simp only [residual,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hs : residual X Y z = X - (Y + fun _ => z) := rfl
  rw [hm,hs]
  simp only [centered,bill,map_sub,map_add,map_smul,smul_eq_mul]
  ring

theorem balance_coeff (L : (Ω → Direction) →ₗ[Direction] Direction)
    (t u a b v : Direction) (g f X Y C : Ω → Direction) (z : Direction)
    (hz : ∀ j ≤ k, coeff j (L (fun _ => z)) = coeff j z) :
    coeff k (centered t b a v - centered u (L (Y*g)) (L g) (L Y)) =
      coeff k (bill (t - (u + L C)) (b - L f) (v - L X) (a - L g)
        (L (C - (f - g*X))) (L (residual X Y z * g)) (L (residual X Y z)) a
        (L X) (L g)) := by
  rw [balance L t u a b v g f X Y C z,map_add]
  suffices coeff k ((L (fun _ => z) - z)*L g) = 0 by rw [this,add_zero]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_eq_zero fun j hj => ?_
  rw [map_sub,hz j (mem_range_succ_iff.mp hj),sub_self,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition
end
