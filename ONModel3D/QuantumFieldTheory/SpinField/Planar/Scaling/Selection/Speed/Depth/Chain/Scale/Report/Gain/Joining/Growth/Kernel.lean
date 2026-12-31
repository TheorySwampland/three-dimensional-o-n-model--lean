module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process

/-! The interval from layer i through the next k+1 updates has one rule.
Both endpoint laws and the block-summed adjoint use that rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent width_extent)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m i j k L₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C : ℝ}
    (x : Passage.Process β a t s)

def stack {B : Type} [Fintype B] (H : ℕ → Word B m → Law B) (i : ℕ) : ∀ k : ℕ, Word B (extent m k) → Law B
  | 0 => H i
  | k+1 => merge (stack H i k) (H (i+k+1))

def kernel (i : ℕ) (k : ℕ) : Word A (extent m k) → Law A :=
  stack (fun j => rule (x.interior j) 0) i k

theorem reports (i k : ℕ) :
    Tile.Reports (x.strict i) (x.strict (i+k+1)) (kernel x i k) := by
  induction k with
  | zero => exact (x.fit i).reports
  | succ k ih => exact reports_merge ih (x.fit (i+k+1)).reports

def sameTime {i j : ℕ} (h : i = j) :
    Hilbert (x.law i) →L[ℝ] Hilbert (x.law j) := by
  subst j
  exact ContinuousLinearMap.id ℝ _

/-- Transport to a fixed final time, with zero extension before the starting time. -/
def forward (i : ℕ) : ∀ j : ℕ, Hilbert (x.law i) →L[ℝ] Hilbert (x.law j)
  | 0 => if h : i = 0 then sameTime x h else 0
  | j+1 => if h : i = j+1 then sameTime x h else (x.step j).comp (forward i j)

theorem forward_self (i : ℕ) (V : Hilbert (x.law i)) : forward x i i V = V := by
  cases i <;> rw [forward,dite_eq_left rfl] <;> rfl

theorem forward_succ (h : i ≤ j) (V : Hilbert (x.law i)) :
    forward x i (j+1) V = x.step j (forward x i j V) := by
  rw [forward,dite_eq_right (by omega : i ≠ j+1)]
  rfl

theorem forward_first (h : i < j) (V : Hilbert (x.law i)) :
    forward x (i+1) j (x.step i V) = forward x i j V := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [forward_succ x (by omega : i ≤ j)]
    rcases (show i ≤ j by omega).eq_or_lt with he|hl
    · subst j
      rw [forward_self,forward_self]
    · rw [forward_succ x hl,ih hl]

theorem adjoint (i k : ℕ) (V : Hilbert (x.law i)) :
    Adjoint (kernel x i k) (blockSum (x.fit i).fine (extent m k) V)
      (forward x i (i+k+1) V) := by
  induction k with
  | zero =>
    rw [forward_succ x (by omega : i ≤ i+0)]
    change Adjoint _ _ (x.step i (forward x i i V))
    rw [forward_self]
    exact Joining.Projection.adjoint_advance (x.fit i).fine (x.strict i)
      (x.interior i) (x.push i) V
  | succ k ih =>
    rw [forward_succ x (by omega : i ≤ i+(k+1))]
    exact adjoint_block (x.fit i).fine (x.fit (i+k+1)).fine ih
      (Joining.Projection.adjoint_advance _ (x.strict _) (x.interior _) (x.push _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
