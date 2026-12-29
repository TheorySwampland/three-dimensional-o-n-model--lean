module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition

/-! Each odd spin character is killed by a single color reflection.
The pullback fixes the interior observable before radial projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net.Window (Atom reflected placed radial)
open scoped RealInnerProductSpace

open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull action action_radial pull_reflected moved action_vector)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Uniqueness.Rank.Radial.Wall.Read (atom equal_of_reads)
open Uniqueness.Rank.Radial
open Stress.Insertion.Radial

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {r : Spacing}

def color (j : Fin 2) : Group3 := (1,⟨1,fun i => decide (i = j)⟩)

private theorem fixed (g : Group3) (X : interior Q 0 r) (h : pull s ho g X.val = X.val) :
    action s ho g (inward s 0 r X) = inward s 0 r X := by
  apply (action s ho g).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply equal_of_reads s.geometry.conformal
  intro w
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,action_radial,
    real_inner_smul_right,← inward_inner,← inward_inner,← real_inner_smul_right,← pull_reflected s ho]
  have he := (pull s ho g).inner_map_map X.val (reflected s.regular.products Δ 0 r (atom w))
  rw [h] at he
  exact he.symm

theorem internal (X : interior Q 0 r) (h : ∀ j : Fin 2, pull s ho (color j) X.val = X.val) :
    Insertion.Radial.Mirror.Internal (inward s 0 r X) := by
  intro a ha
  obtain ⟨j,hj⟩ := not_forall.mp ha
  have hv : moved (color j) a = a := by
    rw [moved,show (color j).1 = 1 from rfl,map_one,Cube.word_one]
    rfl
  have hs : Annulus.Symmetry.factor (color j).2 a.label ≠ 1 := by
    simpa only [Annulus.Symmetry.factor,Signed.sign,color,decide_eq_true_eq] using hj
  have he := (action s ho (color j)).inner_map_map (inward s 0 r X)
    (vector (magneticExtension (normalizedKernel Q)) Δ a)
  rw [fixed s ho _ X (h j),action_vector,hv,real_inner_smul_right] at he
  by_contra hne
  exact hs (mul_right_cancel₀ hne (he.trans (one_mul _).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
