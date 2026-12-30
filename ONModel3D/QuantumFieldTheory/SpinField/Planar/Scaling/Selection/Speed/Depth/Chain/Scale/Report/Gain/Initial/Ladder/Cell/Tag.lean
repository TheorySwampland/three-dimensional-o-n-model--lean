module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Stencil
import Mathlib.Tactic.Ring

/-! The deterministic statistic of a word of tags is
consistent with every subsequent compression. Its approximation by
a magnetic reading is only needed at the final width of that word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Draw (reading sample)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter (Word)
open Recovery.Letter.Tag (Bits sign mark)
open Recovery.Letter.Piece (Row Vector cell)
open Degrade (signal span)
open scoped Classical

variable {q r n : ℕ}

def tags (q r : ℕ) (Δ b : ℝ) (n : ℕ) (x : Word Bits n) : Vector q r := fun k =>
  reading n (fun j y => sign (y j)) ((width n:ℝ)^Δ) (stencil n k.1 b) k.2 x

theorem tags_block (h : Aligned q r n) (Δ b : ℝ) (x : Site → Bits) (i : Site) :
    tags q r Δ b n (block n x i) =
      tally q r 0 n (power Δ n*b) (fun j u => sign (x u j)) i := by
  funext k
  rw [tags,reading,sample,tally,translate h]
  let f (d : Site) := (width n:ℝ)^Δ * sign (x (width n • i+d) k.2)
  have he := stencil_sum n k.1 b f
  rw [← sum_coe_sort _ (fun d => stencil n k.1 b d * f d)] at he
  refine Eq.trans (sum_congr rfl fun d _ => ?_) (he.trans ?_)
  · exact mul_assoc _ _ _
  unfold f power
  rw [← mul_sum]
  ring

private def widen (x : Word Bits n) (d : Site) : Bits :=
  if h : d ∈ box n then x ⟨d,h⟩ else fun _ => false

private theorem widen_block (x : Word Bits n) : block n (widen x) 0 = x := by
  funext d
  simp only [block,child,smul_zero,zero_add,widen,d.property,↓reduceDIte]

theorem tag_signal (h : Aligned q r n) (Δ b : ℝ) (k : ℕ) (x : Word Bits (span n k)) :
    signal (order q r) Δ (tags q r Δ b n) k x = tags q r Δ b (span n k) x := by
  have h' : Aligned q r (span n k) := by rw [Degrade.span_eq]; exact h.left _
  have he := aggregate (Δ := Δ) (tags q r Δ b n) 0 id (fun _ => rfl) b
    (fun j u => sign (widen x u j)) (widen x) (tags_block h Δ b (widen x)) k 0
  have hf := tags_block h' Δ b (widen x) 0
  rw [widen_block] at he hf
  exact he.trans hf.symm

theorem tag_reading {A : Type} (h : Aligned q r n) (Δ b : ℝ) (k : ℕ)
    (x : Word (A × Bits) (span n k)) (i : Row q r × Fin 2) :
    signal (order q r) Δ (tags q r Δ b n) k (fun d => (x d).2) i =
      reading (span n k) mark ((width (span n k):ℝ)^Δ)
        (stencil (span n k) i.1 b) i.2 x := by
  rw [tag_signal h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
