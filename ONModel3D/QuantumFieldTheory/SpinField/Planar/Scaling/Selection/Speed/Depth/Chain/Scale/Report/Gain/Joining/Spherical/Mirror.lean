module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Plane

/-! One positive half gives both the reflected packet Gram and the displaced mirror used by the letter experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Planar.Recovery.Smooth.Exterior (Window)
open Reflect.Readout (pole flip)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Planar.Recovery.Letter.Restart.Symmetry (spin spin_component)
open scoped Matrix

private def origin : Point 2 := Pi.single 0 (1/2)

theorem half_plane (hc : ConformalLaw Q Δ) (hp : PositiveHalf Q) : PlanePositive Q := by
  intro I _ a f hf
  let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hu : U.transpose * U = 1 := by simp [U]
  refine reflected_law U hu origin hc hp _ _ (fun i =>
    ((hf i).1.comp_left (g := fun x : ℝ => x • EuclideanSpace.single (a i) (1:ℝ))
      (zero_smul _ _))) ?_ ?_
  · intro i x hx
    have hx' := (hf i).2 x (tsupport_comp_subset
      (g := fun t : ℝ => t • EuclideanSpace.single (a i) (1:ℝ)) (zero_smul _ _) (f i) hx)
    change 1/2 < (U.mulVec x + origin) 0
    simp only [U,Matrix.one_mulVec,Pi.add_apply,origin,Pi.single_eq_same]
    exact lt_add_of_pos_left _ hx'
  intro i
  apply SchwartzMap.ext
  intro y
  let x := y - origin
  have hy : U.mulVec x + origin = y := by simp [U,x]
  have he : Collision.Mirror.point (1/2) (U.mulVec x + origin) =
      U.mulVec ((coordinateFieldMirror 0).reflect x) + origin := by
    funext j
    simp only [Collision.Mirror.point_apply,U,Matrix.one_mulVec,Pi.add_apply,
      coordinateFieldMirror_reflect_apply]
    by_cases h : j = 0
    · subst j
      simp [origin]
      ring
    simp [h]
  rw [← hy,mirror_test_apply,he,shift_image,shift_image]
  rfl

def turn : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,-1;0,1,0;1,0,0]

theorem turn_orthogonal : turn.transpose * turn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem turn_apply (x : Point 2) : turn.mulVec x = ![-x 2,x 1,x 0] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,turn]

def offset (l : ℕ) : Point 2 := ![(l:ℝ)+1/2,0,0]

def reverse (l : ℕ) (x : Point 2) : Point 2 := ![x 0,x 1,2*(l:ℝ)-x 2]

theorem other_image (l : ℕ) (f : Window (side l)) (x : Point 2) :
    other l f x = f.val (reverse l x) := by
  let c : Point 2 := fun j => (pole l j : ℝ)
  have he : (Planar.Recovery.Letter.Restart.Symmetry.point flip.1).symm (x-c) =
      reverse l x := by
    funext i
    change (if decide (i = 2) then -((x-c) i) else (x-c) i) = _
    fin_cases i <;> simp [reverse,c,pole,sub_eq_add_neg,add_comm]
  change spin flip.2 (f.val ((Planar.Recovery.Letter.Restart.Symmetry.point flip.1).symm
    (x-c))) = _
  rw [he]
  conv_lhs => rw [← sum_component_project f.val,sum_apply,map_sum]
  conv_rhs => rw [← sum_component_project f.val,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spin_component flip.2 j (projectTest (N := 2) j f.val) (reverse l x)]
  exact one_smul ℝ _

theorem turn_mirror (l : ℕ) (x : Point 2) :
    Collision.Mirror.point (1/2) (turn.mulVec x + offset l) =
      turn.mulVec (reverse l x) + offset l := by
  funext i
  rw [Collision.Mirror.point_apply,turn_apply,turn_apply]
  fin_cases i <;> simp [reverse,offset]; ring

theorem mirrors (hc : ConformalLaw Q Δ) (hp : PositiveHalf Q) : Mirrors Q := by
  intro l _
  have hs (f : Window (side l)) : tsupport ⇑f.val ⊆ Metric.closedBall 0 ((l:ℝ)-1/2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Classical.byContradiction fun h => hx (f.property x h)
  apply Reference.Reflection.FinitePositive.extend
  refine reflected_law turn turn_orthogonal (offset l) hc hp _ _
    (fun f => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hs f)) ?_ ?_
  · intro f x hx
    have h := Metric.mem_closedBall.mp (hs f hx)
    rw [dist_zero_right] at h
    have he := (norm_le_pi_norm x 2).trans h
    change 1/2 < (turn.mulVec x + offset l) 0
    rw [turn_apply,Pi.add_apply]
    change 1/2 < -x 2 + ((l:ℝ)+1/2)
    linarith only [(le_abs_self (x 2)).trans he]
  intro f
  apply SchwartzMap.ext
  intro y
  obtain ⟨x,hx⟩ := (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv
    turn turn_orthogonal).surjective (y-offset l)
  change turn.mulVec x = y-offset l at hx
  rw [← eq_sub_iff_add_eq.mp hx,mirror_test_apply,turn_mirror,shift_image,shift_image,other_image]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
