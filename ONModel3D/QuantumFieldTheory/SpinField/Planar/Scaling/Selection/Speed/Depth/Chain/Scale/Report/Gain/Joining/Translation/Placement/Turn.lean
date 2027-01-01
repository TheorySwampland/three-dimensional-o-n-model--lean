module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Turn

/-! Use the original spin permutation. All raw letters in each finite private subtree transform with the chosen local frame. -/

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


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Recovery.Letter.Restart (wide)
variable {m n k : ℕ} {y z : Site}

open Selection.Letter.Packet.Field (origin)
open Selection.Letter.Packet.Field.Symmetry (Covariant)
variable {β : Group3 →* Equiv.Perm A} {p : Decoder Index A} {L : Finset Index} {Δ : ℝ}

open Experiment.Reading (tip shrink reciprocalWidth)
open Recovery.Strong.Mesh (field)
open Carrier.Spin (turn field_turn)
local notation "actDigit" => Recovery.Letter.Restart.Symmetry.digit

theorem shrink_turn (Δ : ℝ) (m : ℕ) (G : Group3) (ω : Field 2) :
    shrink Δ m (transform G ω) = transform G (shrink Δ m ω) := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg (fun u => ((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • ω u)
  apply SchwartzMap.ext
  intro t
  change spin G.2 (f ((reciprocalWidth m).val • (point_linear G.1).symm t)) =
    spin G.2 (f ((point_linear G.1).symm ((reciprocalWidth m).val • t)))
  rw [map_smul (point_linear G.1).symm]

theorem Correspond.turn_sensor (h : Correspond G C Φ Ψ w v)
    (hg : Pullback Φ w g) (hq : Pullback Ψ v q)
    (hp : Uses p L) (hu : ∀ ω, p.law (values tests ω) = U.law ω) (hβ : Covariant β U)
    {S : LatticeFamily} (hS : IsRawField S)
    (Δ : ℝ) (m k : ℕ) (b : Spacing → Spacing) (a : Spacing) (z y : Site)
    (d : ↥(box m)) (r : Fin k → ↥(box m)) (e : ↥(box m)) (x : A) (σ : SpinConfiguration 2) :
    (sensor Δ m (k+2) p q S b a (child m (tip m k (child m y d) r) e)
      (turn G⁻¹ σ)).mass ((β C).symm x) =
    (sensor Δ m (k+2) p g S b a
      (child m (tip m k (child m z (actDigit C.1 m d)) (actDigit C.1 m ∘ r))
        (actDigit C.1 m e)) σ).mass x := by
  rw [sensor,sensor,field_turn hS,shrink_turn]
  exact h.mass hg hq hp hu hβ (align_tip C m k z y d r e) Δ _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
