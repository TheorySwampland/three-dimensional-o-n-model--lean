module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Store
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Canvas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-! On each live component the four physical representatives retain
the same support and degree in each cell. Differentiation takes place
on the sum of the actual compatible insertions. -/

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
    {n : ℕ} {A : ℝ}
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
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

local notation "V₀" => store T f S P ha b p k

open Grid.Local (Depends Separate Pieces)

theorem average_smooth (hf : ∀ j ∈ active n A ha, ContDiff ℝ 3 (f j))
    (hi : i ∈ active n A ha) : ContDiff ℝ 3 (average T f i) := by
  have hs (j : Finset (Cell n)) (hj : j ∈ active n A ha) :
      ContDiff ℝ 3 (inside T f j) :=
    ((hf j hj).add (neg.contDiff.comp ((hf j hj).comp (σ).contDiff))).const_smul _
  exact ((hs i hi).add (reflect.contDiff.comp
    ((hs _ (mirror_live hi)).comp (turn).toContinuousLinearEquiv.contDiff))).const_smul _

theorem store_smooth (hf : ∀ j ∈ active n A ha, ContDiff ℝ 3 (f j)) :
    ContDiff ℝ 3 (V₀) := by
  unfold store
  refine ContDiff.sum fun i hi => ?_
  exact (put ha i).contDiff.comp ((enter S P i).contDiff.comp
    ((average_smooth T f ha hf hi).const_smul ((fee₀) i.card)))

theorem store_pieces (hs : ∀ j ∈ active n A ha, Separate (f j))
    (hd : ∀ j ∈ active n A ha, Depends j (f j)) :
    Pieces (V₀) := by
  intro j hj
  have h₁ := separate T f hs hj
  have h₂ := depends T f hd hj
  constructor
  · intro x a y t
    simp only [Function.comp_apply,coordinate T f S P ha b p k hj,h₁ x a y t,smul_add,smul_sub,map_add,map_sub,map_smul]
    module
  intro x y hxy
  simp only [Function.comp_apply,coordinate T f S P ha b p k hj,h₂ x y hxy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
