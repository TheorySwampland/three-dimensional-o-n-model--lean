module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Projected
import Mathlib.Tactic.Ring

/-! On the coarse output the untrimmed cell score agrees with the
updated potential modulo a single offset. The proof tests every full
output sign, including tests depending on the exterior of the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open UniqueCFT.Report (Law)
open History (Stage Disclosure)
open Draw (Cell Tape)
open Tile (Sample record experiment format joint θ)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open scoped RealInnerProductSpace

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {p : Letters A} {m R R' : ℕ} {i : Cell R}
    {a c d C D M κ δ T : ℝ} {L₀ : ℕ}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S x, 0 < entries p S x)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U)))
    (F : ∀ k, Word A k → ℝ) (j L L' : ℕ)

local notation "J₀" => joint h hp K b (θ j R) l (Tile.phase j R l.length) F j L L'
local notation "T₀" => format h l b K (Tile.phase j R l.length)

variable [Nonempty U] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y}
    {H : Word A m → Law B} {Y Z : Hilbert q}

private theorem divide (x y z u v : ℝ) :
    x+y-z-(u+v) = (x-u)+(y-z-v) := by ring

def error (m L L' : ℕ) (d D c C : ℝ) :=
  (box m).card * (D * exp (-(d*((3*L'+1:ℕ):ℝ)))) + C * exp (-(c*L))

omit [Nonempty U] in
theorem update
    (hh : Homogeneous p) (hh' : Homogeneous q)
    (hl : Disclosure (b ∘ Prod.snd) l) (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hL : L₀ ≤ L) (hR : L ≤ R) (ha : Trial.Radius (width m) L' L)
    (hd : 0 < d) (hfine : Decays p 2 d D F)
    (hs : Tails (historyLaw hp K) (charge hp K l j) M c C L₀)
    (hz : Tendsto (source hp hq K b l j) atTop (𝓝 Z))
    (hy : Adjoint H (blockSum hh m (summed p F)) Y) :
    Pair J₀ hh' (Y + fluctuation hq Z) L ((Hilbert.sample q hq).law Z) (error m L L' d D c C) := by
  intro v hv f hf
  have hi : v ∈ box (8*R) := box_subset (by omega) hv
  have hw : Trace.window L v ⊆ box (8*R) := move_inside hv (by omega)
  have he := hs.centered hh' (coherent hh) (reports hr hK) hz hL hi hw hf
  have hu := block_error h ha hR hv hh hp hK hf hd hfine
  rw [← hy.translated hh hh' f v] at hu
  rw [split_read (i := ⟨v,hi⟩) h hp K b l F j L L' hh hl (by omega) hw f,
    map_add,inner_add_right,divide]
  exact (abs_add_le _ _).trans (add_le_add hu he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
