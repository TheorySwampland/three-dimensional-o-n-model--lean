module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Tick

/-! The common signed clock clears every old letter and each of the two axial reference points on its own region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter Reference Real
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Survey (Index)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {κ : Type} {j : ℕ}
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Contact.Words t}
    {L W : ℝ} {x : Point 2}
local notation "a₀" => Subtype.val (Signal.step F j)


local notation "P₁" => Contact.marks b t j u
local notation "c₁" => Tile.address a₀ (Tile.origin t) x
local notation "c₂" => Tile.address a₀ 0 x
local notation "L₁" => exp (-L*W)
local notation "U₁" => exp (L*W)

theorem primary_tick (hW : 1 ≤ W)
    (hb : ∀ i : Index P₁, Tile.Bounds a₀ L₁ U₁ x
      (Tile.center u (Target.numbering b j u i)) c₁ ((P₁).get i).1) :
    ∀ i : Fin u.toList.length, 4*F.period^(tick F L W) ≤
      QFTInfra.Foundation.radius (x-Tile.center u i) := by
  intro i
  obtain ⟨i,rfl⟩ := (Target.numbering b j u).surjective i
  exact (tick_small F L hW).trans ((hb i).physical.1.trans (Collision.norm_le_radius _))

theorem side_tick (hW : 1 ≤ W) (i : Index P₁)
    (hb : Tile.Bounds a₀ L₁ U₁ x 0 c₂ 0)
    (hb' : Tile.Bounds a₀ L₁ U₁ x (Tile.axis (Tile.scale b u (Target.numbering b j u i)))
      c₂ (Survey.axis ((P₁).get i).2.1)) :
    4*F.period^(tick F L W) ≤ QFTInfra.Foundation.radius x ∧
    4*F.period^(tick F L W) ≤
      QFTInfra.Foundation.radius (x-Tile.axis (Tile.scale b u (Target.numbering b j u i))) := by
  have hx := hb.physical.1
  rw [sub_zero] at hx
  exact ⟨(tick_small F L hW).trans (hx.trans (Collision.norm_le_radius _)),
    (tick_small F L hW).trans (hb'.physical.1.trans (Collision.norm_le_radius _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
