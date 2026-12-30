module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Sum
import Mathlib.Tactic.Ring

/-! The fine cells erased by the positive background can be
set to zero in the original spin sum. This identity is exact before
averaging the erasures, at every intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (combine combine_assoc child offset)
open Recovery.Layer.Match.Stair (multiplier)
open Recovery.Letter
open Piece (Row Vector read)
open Degrade (signal span)
open Cell (Aligned count order tally power block)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {q r n l : ℕ}

def location (l n : ℕ) (x : Site) := offset n (Block.index 0 l x)

def retained (l : ℕ) (a : Word Bool n) (σ : Ω) (j : Fin 2) (x : Site) :=
  take (a (location l n x)) ((σ x).val j)

def fine (ν : ProbabilityMeasure Ω) (q r l : ℕ) (a : Word Bool n) (σ : Ω) (i : Site) :=
  take (a (offset n i)) (read ν 0 l q r i σ)

theorem fine_eq (ν : ProbabilityMeasure Ω) (h : Aligned q r l)
    (a : Word Bool n) (σ : Ω) (i : Site) :
    fine ν q r l a σ i =
      tally q r 0 l (count q r * Bump.unit ν l 1) (retained l a σ) i := by
  funext k
  rw [fine,tally,mul_sum]
  by_cases ha : a (offset n i) = true
  · rw [take,ite_eq_left ha,Pi.zero_apply]
    refine (sum_eq_zero fun x hx => ?_).symm
    simp [retained,location,Block.mem_tile.mp (Piece.subset_tile hx),ha,take]
  rw [take,ite_eq_right ha,Piece.read,Signal.field]
  refine sum_congr rfl fun x hx => ?_
  simp [Cell.unit h,retained,location,Block.mem_tile.mp (Piece.subset_tile hx),ha,take]

theorem partial_eq (hν : IsFreeBoundaryState betaChi ν) (h : Aligned q r l)
    (a : Word Bool n) (σ : Ω) (i : Site) (Δ : ℝ) :
    partialRead (location l n) q r ν (combine n l) i (multiplier ν n l ((width n:ℝ)^Δ)) a σ =
      tally q r 0 (combine n l) (power Δ n * (count q r * Bump.unit ν l 1))
        (retained l a σ) i := by
  funext k
  have hh : power Δ n * Bump.unit ν l 1 = multiplier ν n l ((width n:ℝ)^Δ) *
      Bump.unit ν (combine n l) 1 := by
    rw [power,div_mul_eq_mul_div,Recovery.Layer.Match.Stair.volume hν]
  simp only [partialRead,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Piece.read,missing,
    Signal.field,← sum_sub_distrib,tally,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [deleted,Cell.unit (h.left n),retained,take]
  split
  · ring
  rw [show power Δ n * (count q r * Bump.unit ν l 1) =
    count q r * (power Δ n * Bump.unit ν l 1) from mul_left_comm ..,hh]
  ring

theorem front_signal (hν : IsFreeBoundaryState betaChi ν) (h : Aligned q r l)
    (Δ : ℝ) (k : ℕ) (a : Word Bool (span 1 k)) (σ : Ω) (i : Site) :
    signal (order q r) Δ (Degrade.join (order q r) Δ) k
      (fun d => take (a d) (read ν 0 l q r (child (span 1 k) i d) σ)) =
    partialRead (location l (span 1 k)) q r ν (combine (span 1 k) l) i
      (multiplier ν (span 1 k) l ((width (span 1 k):ℝ)^Δ)) a σ := by
  have hf : (fun d => take (a d) (read ν 0 l q r (child (span 1 k) i d) σ)) =
      block (span 1 k) (fine ν q r l a σ) i := by
    funext d
    rw [block,fine,Split.offset_child]
  rw [hf,partial_eq hν h]
  refine Cell.aggregate _ 0 (fun m => combine m l) (fun m => combine_assoc 1 m l)
    (count q r * Bump.unit ν l 1) _ _ ?_ k i
  intro j
  have he : power Δ 1 = Degrade.factor Δ := by
    have h' := Cell.power_step Δ 0
    rw [Cell.power_zero,mul_one] at h'
    exact h'
  rw [he,← Cell.tally_step]
  exact congrArg (Degrade.join _ _) (funext fun d => fine_eq ν h a σ (child 1 j d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
