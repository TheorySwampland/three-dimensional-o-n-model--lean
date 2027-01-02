module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Variation
import Mathlib.Tactic.Ring

/-! Each observed wall has its own inverse Gram matrix. Its negative
variation cancels the sign of erasure. The two interior indices of
the resulting contraction are ordered by the original facing pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Network Network.Diagram WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words fill wall form)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}

omit [DecidableEq κ] in
theorem link (G H : Matrix κ κ Direction) (i j : κ) :
    (G * H * G) i j = ∑ p : κ × κ, G p.1 j * G i p.2 * H p.2 p.1 := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem wall_erase (b : Book κ) (t : F.Tone) (f h : Words t → Direction)
    (i : Chain (form t)) (l : ℕ)
    (A P : Cut.Program (Cut.Atom (form t)) (Contact.Gates t)) :
    let W := wall b t i l
    let G := Arm.inverse (W.matrix C f)
    let u := fill b t f
    let v := slots b t f h
    variation (A.mul (W.erase P)) u v = variation (A.mul P) u v +
      ∑ q : κ × κ,
        let L := A.mul (W.inside q.1)
        let R := (W.outside q.2).mul P
        (-(L.finish C u * G q.1 q.2 * variation R u v) +
         -(R.finish C u * G q.1 q.2 * variation L u v) +
         L.finish C u * R.finish C u * (G * W.matrix C h * G) q.1 q.2) := by
  intro W G u v
  rw [variation_erase]
  refine congrArg (_ + ·) (sum_congr rfl fun q _ => ?_)
  have hg : u (.inr (W.key q.1 q.2)) = G q.1 q.2 := rfl
  have hv : v (.inr (W.key q.1 q.2)) = -(G * W.matrix C h * G) q.1 q.2 := rfl
  dsimp only
  rw [hg,hv,mul_neg,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
