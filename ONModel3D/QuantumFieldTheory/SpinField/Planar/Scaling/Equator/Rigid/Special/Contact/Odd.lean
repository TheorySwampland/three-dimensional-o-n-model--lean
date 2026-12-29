module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The cutoff kernel under reflection of the time coordinate

Subtracting the dilation leaves a vector with the opposite parity
to the coordinate vector. The centered stencil contributes one more
coordinate sign, including on the two time shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward.Detector (point)
open Trace.Motion (special)
open Stress.Fixed.Construction.Displacement renaming step → axis
open Stress.Fixed.Construction.Displacement.Odd (Parity)
open UniqueCFT (wardVector sqLength)

def flip : Site → Site := (Parity.axial 0).point

def sign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

theorem flip_add (x y : Site) : flip (x+y) = flip x + flip y :=
  (Parity.axial 0).add x y

theorem flip_sub (x y : Site) : flip (x-y) = flip x - flip y := by
  rw [eq_sub_iff_add_eq, ← flip_add, sub_add_cancel]

theorem flip_involutive : Function.Involutive flip :=
  (Parity.axial 0).involutive

theorem flip_norm (z : Site) : ‖flip z‖ = ‖z‖ := by
  have h (x : Site) : ‖flip x‖ ≤ ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    simp only [flip,Parity.point]
    split
    · rw [norm_neg]; exact norm_le_pi_norm _ _
    exact norm_le_pi_norm _ _
  exact le_antisymm (h z) (by simpa only [flip_involutive z] using h (flip z))

theorem flip_mem_offsets {m : ℕ} {z : Site} (hz : z ∈ offsets m) : flip z ∈ offsets m := by
  simpa only [offsets,Finset.mem_sdiff,mem_box_norm,flip_norm] using hz

theorem sign_abs (i : Fin 3) : |sign i| = 1 := by simp [sign]; split <;> simp

theorem sign_mul (i : Fin 3) : sign i * sign i = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_sq (i : Fin 3) : sign i ^ 2 = 1 := by rw [sq, sign_mul]

theorem point_flip (a : Spacing) (z : Site) (i : Fin 3) :
    point a (flip z) i = sign i * point a z i := by
  by_cases hi : i = 0 <;> simp [point,flip,Parity.point,Parity.axial,hi,sign]

theorem remainder_odd (a : Spacing) (p : Point 2) (j : Fin 3) (z : Site) :
    remainder a p j (flip z) = -sign j * remainder a p j z := by
  have hlen (x : Point 2) : sqLength x = ∑ k : Fin 3, x k * x k := rfl
  fin_cases j <;>
    simp [remainder,linear,increment,Trace.Motion.field,Trace.Motion.weight,wardVector,
      single_dotProduct,hlen,Fin.sum_univ_three,point_flip,sign] <;> ring

private theorem flip_axis (i : Fin 3) : flip (axis i) = if i = 0 then -axis i else axis i := by
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hi : i = 0 <;> simp [flip,Parity.point,Parity.axial,hi]
  split <;> simp [flip,Parity.point,Parity.axial,
    Stress.Fixed.Construction.Displacement.step,Pi.single_eq_of_ne hj]

theorem kernel_odd (a : Spacing) (m : ℕ) (p : Point 2) (i j : Fin 3) (z : Site) :
    kernel a m (remainder a p) i j (flip z) =
      -(sign i * sign j) * kernel a m (remainder a p) i j z := by
  have hc (y : Site) : Contact.cut m (flip y) = Contact.cut m y := by
    rw [Contact.cut,flip_norm,Contact.cut]
  by_cases hi : i = 0
  · have hp : flip z + axis i = flip (z-axis i) := by rw [flip_sub,flip_axis,ite_eq_left hi,sub_neg_eq_add]
    have hm : flip z - axis i = flip (z+axis i) := by rw [flip_add,flip_axis,ite_eq_left hi,sub_eq_add_neg]
    rw [kernel,kernel,hp,hm,hc,hc,hc,remainder_odd,remainder_odd,show sign i = -1 by simp [sign,hi]]
    ring
  have hp : flip z + axis i = flip (z+axis i) := by rw [flip_add,flip_axis,ite_eq_right hi]
  have hm : flip z - axis i = flip (z-axis i) := by rw [flip_sub,flip_axis,ite_eq_right hi]
  rw [kernel,kernel,hp,hm,hc,hc,hc,remainder_odd,remainder_odd,show sign i = 1 by simp [sign,hi]]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
