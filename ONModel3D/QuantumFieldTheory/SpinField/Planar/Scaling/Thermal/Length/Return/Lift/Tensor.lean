module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Tensor

/-! The two legs of the mark use the same site and the same
active state. Their difference factors into the gain defect and
the charge-lowering square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Collision.Vertical
open Cloud (Stage spot atom inner Same)
open Collision.Lower (wall direct)
open Replica.Free (Dose)
open List (replicate)
open Collision.Descent (entry)

variable {ν : State}

private theorem inner_pair (hν : Active ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (u v w : Dose) :
    inner ν z a.2 0 ((wall c).height a.2)
      (Vertical.pair o (spot 0 a) u w i j) (Vertical.pair o (spot 0 a) v w i j) =
      gain ν z c a j u v * loss ν z c a i w := by
  cases o <;> simp [Vertical.pair, Active.inner_tensor hν, gain, loss, mul_comm]

theorem square_split_at (hν : Active ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (l : Site) :
    square ν z c a (splitDiff o (spot 0 a) i j l) =
      defect ν z c a j l * loss ν z c a i (atom l) := by
  have hs := (insert_core o (spot 0 a) i j l).sub
    (Same.refl (separate o (spot 0 a) (atom l) i j))
  rw [square, splitDiff, hs.inner_left, hs.inner_right, Active.inner_sub_self hν]
  simp only [separate, inner_pair hν z c a, defect]
  ring

theorem square_separate_at (hν : Active ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (v : Dose) (m : ℝ) :
    square ν z c a (separate o (spot 0 a) v i j - m • core o (spot 0 a) (i-1) (j+1)) =
      gain ν z c a j (spot 0 a) (spot 0 a) *
        (entry (direct ν z c a v) i 1 i 1 -
          2 * m * entry (direct ν z c a v) i 0 (i-1) 1 +
          m^2 * entry (direct ν z c a v) (i-1) 0 (i-1) 0) := by
  have he := Active.one_comm hν z a.2 0 ((wall c).height a.2)
    (replicate i (spot 0 a)) [v] (replicate (i-1) (spot 0 a)) []
  rw [square, Active.inner_sub_self hν, Cloud.inner_smul_right, Cloud.inner_smul_left,
    Cloud.inner_smul_right]
  cases o <;> simp only [separate, Vertical.pair, core, Cloud.power, Bool.false_eq_true, ↓reduceIte,
    Active.inner_tensor hν, gain, direct, Active.entry_front hν,
    List.replicate_succ, List.replicate_zero, he] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
