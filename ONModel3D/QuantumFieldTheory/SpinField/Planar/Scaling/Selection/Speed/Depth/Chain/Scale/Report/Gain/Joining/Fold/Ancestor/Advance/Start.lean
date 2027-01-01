module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Unread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator

/-! An exterior term computed on the smaller box remains visible on every larger box. This gives the initial projection loss exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open UniqueCFT.Report (Law)

variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X]
    {p : Law Ω} {q : Law X} {a : Ω → X} {b : Ω → Y} {c : X → Z}
    {W : Ω → Direction} {V f : X → Direction}

theorem start_gap (hW : ∀ x, constantCoeff (W x) = 1)
    (h : ∀ x y, b x = b y → c (a x) = c (a y)) (z : Ω) :
    conditional p.mass b W (centeredTest q c V f ∘ a) z =
      conditional p.mass b W (f ∘ a) z - conditional q.mass c V f (a z) := by
  let A := conditional q.mass c V f ∘ a
  have hv : conditional p.mass b W A z = A z := by
    have hu : constantCoeff (project univ p.mass b W z) ≠ 0 := by
      rw [project_one p.positive hW]
      exact one_ne_zero
    rw [conditional,project_mul (b := b) (V := A) p.mass W
      (fun x y h' => conditional_same _ _ _ (h x y h')),mul_right_comm,
      PowerSeries.mul_inv_cancel _ hu,one_mul]
  exact (conditional_sub p b W (f ∘ a) A z).trans
    (congrArg (conditional p.mass b W (f ∘ a) z - ·) hv)

open Reference Exterior Recovery.Letter Recovery.Layer.Band.Tree

theorem outer_read {A : Type} {m n : ℕ} (h : n ≤ m) (D : Finset Site)
    {x y : Word A m} (he : Exterior.read D x = Exterior.read D y) :
    Exterior.read D (extract h x) = Exterior.read D (extract h y) := by
  funext i
  obtain ⟨hi,ho⟩ := mem_sdiff.mp i.property
  exact congrFun he ⟨i.val,mem_sdiff.mpr ⟨Critical.Cut.box_subset h hi,ho⟩⟩

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
