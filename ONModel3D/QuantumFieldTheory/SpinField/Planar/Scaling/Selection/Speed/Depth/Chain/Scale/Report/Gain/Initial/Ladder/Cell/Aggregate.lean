module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Propagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A deterministic sum on a ternary tile. Compression of
the child signals gives the same result as a direct sum over the
original coordinates with a single power of the total width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine width_combine group grid child child_child)
open Recovery.Letter (Word)
open Recovery.Letter.Piece (Row Vector cell)
open Degrade (Branch span signal)

variable {X : Type} {q r n : ℕ} {Δ : ℝ}

def power (Δ : ℝ) (n : ℕ) := (width n:ℝ)^Δ / (width n:ℝ)^3

theorem power_zero (Δ : ℝ) : power Δ 0 = 1 := by
  simp [power,width]

theorem power_step (Δ : ℝ) (n : ℕ) :
    power Δ (combine 1 n) = Degrade.factor Δ * power Δ n := by
  rw [power,width_combine,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_pow,Degrade.factor,power,show (width 1:ℝ) = 3 by norm_num [width]]
  ring

def tally (q r : ℕ) (c : Site) (L : ℕ) (b : ℝ) (F : Fin 2 → Site → ℝ) (i : Site) :
    Vector q r := fun j => b * ∑ x ∈ cell c L i j.1, F j.2 x

theorem tally_step (Δ : ℝ) (q r : ℕ) (c : Site) (L : ℕ) (b : ℝ)
    (F : Fin 2 → Site → ℝ) (i : Site) :
    Degrade.join (order q r) Δ (fun d => tally q r c L b F (child 1 i d)) =
      tally q r c (combine 1 L) (Degrade.factor Δ*b) F i := by
  funext j
  simp only [Degrade.join,tally,sum_cell,← mul_sum,mul_assoc]

def block (n : ℕ) (w : Site → X) (i : Site) : Word X n := fun d => w (child n i d)

theorem group_block (g n : ℕ) (w : Site → X) (i : Site) (d : ↥(box g)) :
    group X g n (block (combine g n) w i) d = block n w (child g i d) := by
  funext j
  exact congrArg w (child_child i d j).symm

theorem aggregate (f : Word X n → Vector q r)
    (c : Site) (L : ℕ → ℕ) (hL : ∀ k, L (combine 1 k) = combine 1 (L k))
    (b : ℝ) (F : Fin 2 → Site → ℝ) (w : Site → X)
    (h : ∀ i, f (block n w i) = tally q r c (L n) (power Δ n*b) F i)
    (k : ℕ) (i : Site) :
    signal (order q r) Δ f k (block (span n k) w i) =
      tally q r c (L (span n k)) (power Δ (span n k)*b) F i := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    rw [signal]
    conv_rhs => rw [show span n (k+1) = combine 1 (span n k) from rfl,
      hL,power_step,mul_assoc,← tally_step]
    refine congrArg (Degrade.join _ _) (funext fun d => ?_)
    exact (congrArg (signal (order q r) Δ f k) (group_block 1 (span n k) w i d)).trans
      (ih (child 1 i d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
