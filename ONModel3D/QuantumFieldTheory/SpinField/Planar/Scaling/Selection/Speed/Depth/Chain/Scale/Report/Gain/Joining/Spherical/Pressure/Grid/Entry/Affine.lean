module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Affine
import Mathlib.Tactic.Module

/-! The representative is separately affine and depends only on the
original cells of its own visited support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n b k : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_member)
open Grid.Local (Depends Separate)

theorem spin_single (i : Cell n) (v : U) :
    (σ) (Pi.single i v) = Pi.single i (T v) := by
  funext j
  change T ((Pi.single i v : Cell n → U) j) = _
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]

theorem turn_single (i : Cell n) (v : U) :
    (turn) (Pi.single i v) = Pi.single i.mirror v := by
  funext j
  change (Pi.single i v : Cell n → U) j.mirror = _
  by_cases hj : j = i.mirror
  · subst j
    rw [Cell.mirror_mirror,Pi.single_eq_same,Pi.single_eq_same]
  have he : j.mirror ≠ i := fun h => hj (j.mirror_mirror.symm.trans (congrArg Cell.mirror h))
  rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne hj]

theorem separate (hf : ∀ j ∈ active n A ha, Separate (f j)) (hi : i ∈ active n A ha) :
    Separate (average T f i) := by
  have hs (j : Finset (Cell n)) (hj : j ∈ active n A ha) : Separate (inside T f j) := by
    intro x a y t
    simp only [inside,map_add,map_smul,spin_single,hf j hj x a y t,
      hf j hj ((σ) x) a (T y) t,map_sub]
    module
  intro x a y t
  simp only [average,map_add,map_smul,turn_single,hs i hi x a y t,
    hs _ (mirror_live hi) ((turn) x) a.mirror y t,map_sub]
  module

theorem depends (hf : ∀ j ∈ active n A ha, Depends j (f j)) (hi : i ∈ active n A ha) :
    Depends i (average T f i) := by
  have hs (j : Finset (Cell n)) (hj : j ∈ active n A ha) : Depends j (inside T f j) := by
    intro x y h
    have hd : Set.EqOn ((σ) x) ((σ) y) ↑j := fun i hi => congrArg T (h hi)
    rw [inside,inside,hf j hj _ _ h,hf j hj _ _ hd]
  intro x y h
  have hd : Set.EqOn ((turn) x) ((turn) y) ↑(mirror i) := by
    intro a ha
    have h₀ := mirror_member ha
    rw [mirror_twice] at h₀
    exact h h₀
  rw [average,average,hs i hi _ _ h,hs _ (mirror_live hi) _ _ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
