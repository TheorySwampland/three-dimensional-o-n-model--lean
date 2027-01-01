module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Rotated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Turn

/-! The bottom readings at corresponding caps transform with the common signed permutation before the first private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
variable {π : Rotation}

open Recovery.Layer.Band.Tree (child)
open Experiment.Reading (tip)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Symmetry (Covariant)
local notation "actDigit" => Recovery.Letter.Restart.Symmetry.digit

theorem At.action (G : Group3) (hi : At s m i d origin Δ v) (hj : At s m j d origin Δ w)
    (h : number (s.width m) i = Spherical.Atlas.Cell.turn G.1 (number _ j))
    {B : Type} [Fintype B] {β : Group3 →* Equiv.Perm B} {V : Reader B}
    {Q : FieldLaw 2} {a₀ : Spacing} {p : Decoder Index B} (hp : Uses p L)
    (hu : ∀ ω, p.law (values tests ω) = (rebase Q a₀ V).law ω) (hβ : Covariant β V)
    {S : LatticeFamily} (hS : IsRawField S)
    (q k : ℕ) (b : Spacing → Spacing) (a : Spacing) (z y : Site)
    (u : ↥(box q)) (r : Fin k → ↥(box q)) (e : ↥(box q)) (x : B) (σ : SpinConfiguration 2) :
    (sensor Δ q (k+2) p w.image S b a (child q (tip q k (child q y u) r) e)
      (Carrier.Spin.turn G⁻¹ σ)).mass ((β G).symm x) =
    (sensor Δ q (k+2) p v.image S b a
      (child q (tip q k (child q z (actDigit G.1 q u)) (actDigit G.1 q ∘ r))
        (actDigit G.1 q e)) σ).mass x :=
  (rotated G h).turn_sensor hi.pullback hj.pullback hp hu (rebased hβ Q a₀)
    hS Δ q k b a z y u r e x σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
