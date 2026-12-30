module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read only the fine tiles in one row. Its magnetic target
has the same normalization as the direct projection, up to the
single multiplier for the change of lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match (coarse place blend magnetic_apply)
open Recovery.Layer.Match.Draw (target)
open Recovery.Layer.Match.Stair (flat multiplier)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Piece (Row cell read)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {q r n : ℕ}

def stencil (n : ℕ) (a : Row q r) (b : ℝ) (d : Site) :=
  if d ∈ cell 0 n 0 a then b/(width n:ℝ)^3 else 0

theorem stencil_bound {b : ℝ} (hb : 0 < b) (a : Row q r) (d : Site) :
    |stencil n a b d| ≤ b/(width n:ℝ)^3 := by
  unfold stencil
  split
  · exact (abs_of_nonneg (by positivity)).le
  rw [abs_zero]
  positivity

theorem stencil_sum (n : ℕ) (a : Row q r) (b : ℝ) (f : Site → ℝ) :
    ∑ d ∈ box n, stencil n a b d * f d =
      b/(width n:ℝ)^3 * ∑ d ∈ cell 0 n 0 a, f d := by
  rw [mul_sum]
  symm
  refine (sum_congr rfl ?_).trans (sum_subset (fun _ hd => subset hd) ?_)
  · intro d hd
    rw [stencil,ite_eq_left hd]
  intro d _ hd
  rw [stencil,ite_eq_right hd,zero_mul]

theorem target_eq (hν : IsFreeBoundaryState betaChi ν) (h : Aligned q r n)
    (o : Site) (l : ℕ) (z a : ℝ) (i : Site) (σ : Ω) (k : Row q r × Fin 2) :
    target o l n (flat ν l) z (stencil n k.1 (count q r/a)) k.2 i σ =
      multiplier ν n l z / a * read ν o (combine n l) q r i σ k := by
  rw [Recovery.Layer.Match.Draw.target,coarse,blend,stencil_sum,Recovery.Letter.Piece.read,
    Signal.field,← mul_sum,unit (h.right l),expand h]
  simp only [place,magnetic_apply,flat,StatisticalMechanics.shift,← mul_sum]
  have hh := Recovery.Layer.Match.Stair.volume hν l n z
  calc
    _ = (z * Recovery.Letter.Bump.unit ν l 1 / (width n:ℝ)^3) *
        (count q r / a) *
        ∑ x ∈ cell 0 n 0 k.1, ∑ d ∈ box l,
          (σ (Mesh.Root.Block.center (Mesh.Root.Block.center o (combine n l) i) l x + d)).val k.2 := by
        ring
    _ = _ := by rw [hh]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
