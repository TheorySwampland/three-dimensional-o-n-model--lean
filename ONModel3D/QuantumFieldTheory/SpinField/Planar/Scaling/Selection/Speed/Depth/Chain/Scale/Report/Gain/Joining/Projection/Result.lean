module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Control

/-! The phase-averaged posterior of the very same joint experiment
used for the redraw. Both constants are independent of the fine and
coarse observation radii. -/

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

variable [Nonempty B] {e E : ℝ}

def expense (m L L' : ℕ) (d D c C e E : ℝ) :=
  error m L L' d D c C + E*(1-exp (-e))⁻¹*exp (-(e*(3*L:ℕ)))

omit [Nonempty U] in
theorem result
    (hh : Homogeneous p) (hh' : Homogeneous q)
    (hl : Disclosure (b ∘ Prod.snd) l) (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hL : L₀ ≤ L) (hR : L ≤ R) (ha : Trial.Radius (width m) L' L)
    (hd : 0 < d) (hfine : Decays p 2 d D F)
    (hs : Tails (historyLaw hp K) (charge hp K l j) M c C L₀)
    (hz : Tendsto (source hp hq K b l j) atTop (𝓝 Z))
    (hy : Adjoint H (blockSum hh m (summed p F)) Y)
    (hκ : 0 < κ) (hT : 0 ≤ T)
    (hw : (T₀).Presents J₀ p q F j L L' L κ T)
    (he : 0 < e) (hW : Tier.Slim hq 2 e E (Y + fluctuation hq Z)) :
    (J₀).Projected q (canon hq (Y + fluctuation hq Z)) L ((Hilbert.sample q hq).law Z)
      (budget m l.length D T κ) (expense m L L' d D c C e E) := by
  refine projected hh' hq he hW hR ?_ ?_
  · exact moment_of_presents h ha hR hw hκ hT hh hp hd hfine
  exact update h hp K b l F j L L' hh hh' hl hr hK hL hR ha hd hfine hs hz hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
