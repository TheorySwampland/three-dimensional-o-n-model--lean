module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Bound

/-! Assign the scalar factor in the unused replica to the
opposite signs of the inserted word. Together with both copies of its
window weight this pays for the surviving word exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J E F : Type} [Fintype I] [Fintype J]

namespace Layout
variable {X : Layout I E} {Y : Layout J F}

theorem rate_nonneg (n : ℕ) (hd : 1 ≤ D) : 0 ≤ rate n D :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hd) _)

def mark {ν : Collision.State} (Y : Layout J F) (a b : F) (s : Bool) :=
  Y.weight a * Y.weight b * corr ν (double (Y.word a) (Y.word b) (!s))

theorem Ready.mark_bound (hY : Y.Ready ν z D 2) (hν : Active ν) (hz : 0 ≤ z)
    (a b : F) (s : Bool) :
    Y.mark (ν := ν) a b s ≤
      z^(Fintype.card J * 2) * (rate (Fintype.card J * 2) D * Y.unit a b s) := by
  have hh := rate_nonneg (Fintype.card J * 2) hY.slots.one
  have ht := hY.unit_nonneg a b s
  by_cases ha : Y.weight a = 0
  · rw [mark,ha,zero_mul,zero_mul]
    positivity
  by_cases hb : Y.weight b = 0
  · rw [mark,hb,mul_zero,zero_mul]
    positivity
  have hp := (hY.slots.pair Y.q (hY.inside a ha)
    (hY.inside b hb) (!s)).bound hν hz hY.slots.one
  have h₁ := hY.nonneg a
  have h₂ := hY.nonneg b
  have hw := mul_le_mul (hY.bound a) (hY.bound b) (hY.positive b) (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (hν.corr_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ z^(Fintype.card J * 2) * (Y.cost a*Y.cost b))).trans_eq ?_)
  · rw [word,word]
    ring
  · rw [unit]
    ring

def width (I J : Type) [Fintype I] [Fintype J] :=
  Fintype.card I + Fintype.card J * 2

def scalar (ν : Collision.State) (X : Layout I E) (Y : Layout J F)
    (s : Bool) (i : E) (a b : F) := X.weight i * Y.mark (ν := ν) a b s

theorem scalar_nonneg (hν : Active ν) (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (s : Bool) (i : E) (a b : F) : 0 ≤ scalar ν X Y s i a b :=
  mul_nonneg (hX.positive i) (mul_nonneg (mul_nonneg (hY.positive a) (hY.positive b))
    (hν.corr_nonneg _))

theorem scalar_bound (hν : Active ν) (hz : 0 ≤ z)
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2) (s : Bool) (i : E) (a b : F) :
    scalar ν X Y s i a b ≤ z^(width I J) *
      (X.cost i * (rate (Fintype.card J * 2) D * Y.unit a b s)) := by
  have hi := hX.bound i
  rw [mul_one] at hi
  have hw := hX.nonneg i
  refine (mul_le_mul hi (hY.mark_bound hν hz a b s)
    (mul_nonneg (mul_nonneg (hY.positive a) (hY.positive b))
      (hν.corr_nonneg _)) (by positivity)).trans_eq ?_
  rw [width,pow_add]
  ring

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
