module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Cross.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Reflect

/-! # Four terms of a physical difference on a plane

Only the indices of the second reading carry the reflection character.
The signed normal displacement in the resulting finite sum matches
the lattice formula exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Visible.Spin (Family)
open Current.Lattice.Unique (flipMatrix flipMatrix_orthogonal flipMatrix_mulVec)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)

private theorem flip_tensor (X : Family (Ambient Q)) (i j : Fin 3) :
    Parity.rotate (flipMatrix 2) X i j = (Pair.sign i * Pair.sign j) • X i j := by
  simp [Parity.rotate,flipMatrix,Matrix.diagonal_apply,ite_smul,Pair.sign]

theorem flip_axis (u : ℝ) (i : Fin 3) :
    Current.Lattice.Unique.flip 2 (u • QFTInfra.CFT.axis (d := 2) i) =
      Pair.sign i • (u • QFTInfra.CFT.axis (d := 2) i) := by
  funext j
  by_cases hi : j = i
  · subst j
    by_cases h : i = 2
    · subst i
      simp [Current.Lattice.Unique.flip,Pair.sign]
    simp [Current.Lattice.Unique.flip,Pair.sign,h]
  by_cases h : j = 2
  · subst j
    simp [Current.Lattice.Unique.flip,QFTInfra.CFT.axis,hi]
  simp [Current.Lattice.Unique.flip,QFTInfra.CFT.axis,h,hi]

private theorem difference (x y z : Point 2) (F G : Ambient Q) :
    ⟪shift s x F - F,shift s y G - shift s z G⟫ =
      ⟪F,shift s (y-x) G⟫ - ⟪F,shift s y G⟫ - ⟪F,shift s (z-x) G⟫ + ⟪F,shift s z G⟫ := by
  rw [inner_sub_right,inner_sub_left,inner_sub_left,shift_inner,shift_inner]
  abel

variable (X : Family (Ambient Q))
    (hr : ∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ i j,
      turn s hw hO (X i j) = Parity.rotate O X i j)

include hr

theorem cross_plane_flip (ρ h : ℝ) (j : Fin 3) :
    let A := fun i => h • QFTInfra.CFT.axis (d := 2) i
    let F := fun i k (x : Point 2) => ⟪X i j,shift s x (X k j)⟫
    let z : Point 2 := Pi.single 2 (2*ρ)
    ⟪jump s X j h,plane s hw 2 ρ (jump s X j h)⟫ =
      ∑ i, ∑ k, Pair.sign k * Pair.sign j *
        (F i k (z+Current.Lattice.Unique.flip 2 (A k)-A i) -
          F i k (z+Current.Lattice.Unique.flip 2 (A k)) - F i k (z-A i) + F i k z) := by
  intro A F z
  have he (k : Fin 3) :
      plane s hw 2 ρ (shift s (A k) (X k j) - X k j) =
        (Pair.sign k * Pair.sign j) •
          (shift s (z+Current.Lattice.Unique.flip 2 (A k)) (X k j) - shift s z (X k j)) := by
    change shift s z (turn s hw (flipMatrix_orthogonal 2) _) = _
    rw [map_sub,turn_shift,flipMatrix_mulVec,hr,flip_tensor,map_smul,map_sub,map_smul,
      map_smul,shift_add,smul_sub]
  simp only [jump,map_sum,sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [he,real_inner_smul_right,difference]

theorem cross_plane (ρ h : ℝ) (j : Fin 3) :
    let A := fun i => h • QFTInfra.CFT.axis (d := 2) i
    let F := fun i k (x : Point 2) => ⟪X i j,shift s x (X k j)⟫
    let z : Point 2 := Pi.single 2 (2*ρ)
    ⟪jump s X j h,plane s hw 2 ρ (jump s X j h)⟫ =
      ∑ i, ∑ k, Pair.sign k * Pair.sign j *
        (F i k (z+Pair.sign k • A k-A i) -
          F i k (z+Pair.sign k • A k) - F i k (z-A i) + F i k z) := by
  simpa only [flip_axis] using cross_plane_flip s hw X hr ρ h j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
