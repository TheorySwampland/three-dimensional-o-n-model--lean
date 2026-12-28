module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Odd

/-! The four quarter turns, optionally followed by central inversion,
are signed permutations. The quadratic velocity changes sign after
the velocity slots are relabelled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed Matrix

def perm : Fin 4 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.refl _, Equiv.swap 0 1]

def signs : Fin 4 → Fin 3 → Bool :=
  ![![true,true,true],![false,true,true],![false,false,true],![true,false,true]]

def flips (i : Fin 4) (s : Bool) : Fin 3 → Bool :=
  fun j => if s then !(signs i j) else signs i j

theorem cube_turn (i : Fin 4) : cubeMatrix (perm i) (signs i) = Positive.turn i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [cubeMatrix,perm,signs,Positive.turn,direction,Equiv.swap_apply_def,
      Matrix.one_apply,Matrix.diagonal_apply]

theorem cube_frame (i : Fin 4) (s : Bool) : cubeMatrix (perm i) (flips i s) = frame i s := by
  cases s
  · exact cube_turn i
  · change cubeMatrix (perm i) (flips i true) = -Positive.turn i
    rw [← cube_turn]
    ext j k
    by_cases e : perm i j = k <;> cases h : signs i j <;> simp [cubeMatrix,flips,h,e,direction]

theorem transpose_turn (i : Fin 4) :
    (Positive.turn i)ᵀ = Positive.turn (Equiv.swap 1 3 i) := by
  fin_cases i <;> norm_num [Positive.turn, Equiv.swap_apply_def] <;>
    ext j k <;> fin_cases j <;> fin_cases k <;> rfl

theorem frame_polarization (i : Fin 4) (s : Bool) (A : Tensor) :
    (frame i s)ᵀ * A * frame i s = Positive.rotate (Equiv.swap 1 3 i) A := by
  have he : (Positive.turn (Equiv.swap 1 3 i))ᵀ = Positive.turn i := by
    rw [← transpose_turn,transpose_transpose]
  rw [Positive.rotate,he,← transpose_turn]
  cases s <;> simp [frame]

theorem frame_zero : frame 0 true = -1 := rfl

theorem flip_pos (y : Point 2) :
    cubeMatrix (perm 0) (flips 0 true) *ᵥ y = -y := by
  rw [cube_frame,frame_zero,neg_mulVec,one_mulVec]

theorem flip_relabel : Chain.relabel (perm 0) = Equiv.refl _ := by
  ext b <;> rfl

theorem flip_sign (b : Axis) : Chain.sign (perm 0) (flips 0 true) b = Response.Flux.parity b := by
  unfold Chain.sign Response.Flux.parity
  rw [cube_frame,frame_zero,det_neg,det_one]
  have he : flips 0 true = fun _ => false := by ext j; fin_cases j <;> rfl
  rw [he]
  split <;> norm_num [direction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
