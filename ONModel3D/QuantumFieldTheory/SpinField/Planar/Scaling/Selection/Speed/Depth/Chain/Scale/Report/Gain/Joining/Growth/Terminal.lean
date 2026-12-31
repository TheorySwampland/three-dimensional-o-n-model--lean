module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Ports
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Supply

/-! Inspect the terminal annulus with all the descendants at its center.
The same finite history law suffices at every output radius. -/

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

open Joining.Projection (costAt)
open Recovery.Layer.Band.Tree (child)

def terminal (e : Experiment A m) (i k : ℕ) : Ports e.State where
  all z w v := (∀ d, e.read i w (child (extent m k) z d) = e.read i v (child (extent m k) z d)) ∧
    e.read (i+k+1) w z = e.read (i+k+1) v z
  visible z w v := e.read (i+k+1) w z = e.read (i+k+1) v z
  kept z w v := e.read (i+k+1) w z = e.read (i+k+1) v z

variable {x} {ι : Type} {l : Filter ι} {e : ι → Experiment A m}

def Screens (l : Filter ι) (e : ι → Experiment A m) (L₀ : ℕ) (d D : ℝ) : Prop :=
  ∀ i k : ℕ, ∀ {w n : ℕ}, 3*w ≤ 2*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ j in l, Deep (e j).mass (terminal (e j) i k) 0 w n (costAt d D n)

theorem Actual.full [l.NeBot] (h : Actual x l e) (hs : Screens l e L₀ d D) :
    Inspected x L₀ d D := by
  refine h.inspected ?_
  intro i k w n N hn hw hl
  filter_upwards [hs i k (w := w) (n := n-4) (by omega) (by omega) hl] with j hj
  refine ⟨_,restrict_deep hj ((Nat.sub_le n 4).trans hn),?_⟩
  exact projects (P := terminal (e j) i k) (fun _ _ _ he => he.1)
    (fun _ _ _ he => he.2) (fun _ _ _ he => he) (fun _ _ _ he => he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
