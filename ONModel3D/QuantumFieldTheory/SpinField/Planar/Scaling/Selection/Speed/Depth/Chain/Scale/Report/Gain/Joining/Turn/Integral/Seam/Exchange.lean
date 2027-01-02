module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Product

/-! Cross the two measured duals around the variation of the template Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Acceleration.Start.Transfer (Pair)
open Rigid (pairNodes pairSign transformed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {g : Group3} {D : Pair F → ℝ}

def crossing (F : Frame κ) (D : Pair F → ℝ) (i : Pair F × Pair F) :=
  D (i.2.1,i.1.2) * D (i.1.1,i.2.2)

local notation "A" => Finset Item × Finset Item
local notation "sign" => pairSign F g
local notation "X" => fun i => transformed g (pairNodes F i)
local notation "Y" => pairNodes F

theorem exchanged (hD : Rigid.Fixed F D g) (V : A × A → ℝ) :
    (∑ i : Pair F × Pair F, crossing F D i *
      (sign i.1 * sign i.2 * V (X i.1,X i.2))) =
    ∑ i : Pair F × Pair F, crossing F D i * V (Y i.1,Y i.2) := by
  have h := product D sign X Y (fun f => hD (fun a b => f (a,b)))
    (V ∘ exchange (Finset Item))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Fintype.sum_equiv (exchange (Fin F.ends.count)) _ _ fun i => ?_
    have hs : sign i.1 * sign i.2 =
        sign (i.2.1,i.1.2) * sign (i.1.1,i.2.2) := by
      unfold pairSign
      dsimp only
      ac_rfl
    rw [hs]
    rfl
  exact Fintype.sum_equiv (exchange (Fin F.ends.count)) _ _ fun i => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
