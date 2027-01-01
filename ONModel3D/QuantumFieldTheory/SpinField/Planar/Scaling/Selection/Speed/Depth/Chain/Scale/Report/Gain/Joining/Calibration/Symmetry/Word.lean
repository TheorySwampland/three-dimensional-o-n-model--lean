module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Correct

/-! Rotate the word and the child locations by the same permutation.
The enlarged active cube is invariant under the spatial part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_box digit)
open scoped Classical

variable {A : Type} {m r : ℕ} (β : Group3 →* Equiv.Perm A)

def pull (g : Group3) (m : ℕ) : Equiv.Perm (Word A m) :=
  (Equiv.arrowCongr (digit g.1 m) (β g)).symm

theorem pull_apply (g : Group3) (w : Word A m) :
    pull β g m w = (β g).symm ∘ w ∘ digit g.1 m := rfl

theorem digit_mul (g h : Group3) (i : ↥(box m)) :
    digit (g*h).1 m i = digit g.1 m (digit h.1 m i) := by
  apply Subtype.ext
  change site (g.1*h.1) i.val = site g.1 (site h.1 i.val)
  rw [map_mul]
  rfl

theorem pull_mul (g h : Group3) (w : Word A m) :
    pull β h m (pull β g m w) = pull β (g*h) m w := by
  funext i
  simp only [pull_apply,Function.comp_apply,digit_mul,map_mul]
  rfl

theorem same (g : Group3) (w v : Word A m)
    (hw : ∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i)
    (i : ↥(box m)) (hi : i.val ∈ box (m-r)) :
    pull β g m w i = pull β g m v i :=
  congrArg (β g).symm (hw (digit g.1 m i) ((site_box g.1 _ _).mp hi))

def symmetrize (f : Word A m → A → ℝ) (w : Word A m) (a : A) :=
  (Fintype.card Group3:ℝ)⁻¹ * ∑ g, f (pull β g m w) ((β g).symm a)

theorem symmetric (f : Word A m → A → ℝ) : Equivariant β (symmetrize β f) := by
  intro g w a
  change symmetrize β f (pull β g m w) _ = _
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_)
  rw [pull_mul,Equiv.coe_mulLeft,map_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
