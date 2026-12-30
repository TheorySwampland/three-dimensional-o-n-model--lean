module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group

/-! Compatibility of the finite table with the complete joint record.
The tape can carry a corrected channel on every cell. Its log density
contains all private random variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Recovery.Layer.Band.Tree (combine)
open Real (exp log)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' : ℕ}
variable [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty U]
    [MeasurableSpace U] [MeasurableSpace V]

namespace Tape

variable (W : Tape Ω Θ U V C E s m R) (J : Joint Ω Θ U V R' R)

structure Presents (u : Letters U) (v : Letters V) (F : ∀ k, Word U k → ℝ)
    (p l L' L : ℕ) (κ D : ℝ) : Prop where
  complete : W.Complete
  exact : J.Exact u v
  floor : Lower u κ
  positive : ∀ y, 0 < entries v (box (8*R)) y
  top : J.Y = W.top
  inside : ∀ (x : Ω) (i : Cell R) (z : ↥(box m)),
    Carrier.extend (J.X x) (point m i.val z.val) = W.input (W.cell i x) z
  outside : ∀ x z, W.extra x = W.extra z → ∀ i ∉ box (combine (8*R) m),
    Carrier.extend (J.X x) i = Carrier.extend (J.X z) i
  likelihood : ∀ x, log (J.Q.mass x) = log (entries u (box (8*R')) (J.X x)) +
    ∑ i, W.logK (W.cell i x)
  bounded : ∀ c, |W.logK c| ≤ D
  lower : ∀ t (i : Cell R), i.val ∈ box (3*R+2*L) → ∀ j x, κ ≤ W.rate J p l t (j,i) x
  reading : ∀ t (i : Cell R), i.val ∈ box (3*R+2*L) → ∀ x,
    J.A t i.val x = block J m F L' i.val x + W.fee J p l t i x

def Guarded (p l : ℕ) (d D : ℝ) : Prop :=
  ∀ t (e : Task s R), e.2.val ∈ box (3*R) →
    Deep J.Q.mass (W.ports p t e) e.2.val 0 l (D*(1+(l:ℝ))^3*exp (-(d*l)))

end Tape

/-- A finite color number has to agree with the full order only
for pairs in one local conditioning window. -/
def Coloring (p D L : ℕ) : Prop :=
  ∃ f : Site → ℕ, (∀ i, f i ≤ D*L^3) ∧
    ∀ i j, i ∈ Trace.window (2*L) j → Phase.address p i < Phase.address p j → f i < f j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
