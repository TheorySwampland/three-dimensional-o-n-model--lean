module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pinned

/-! Convert the two units at fixed positions without changing
the exterior reading or the location of the insertion. Each of
the two selected legs supplies one actual divisor ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow
open Network.Flow.Mark (Space Leg token)
open Critical (Spacing)
open Selection.Reference (Expansion)
open QFTInfra.Foundation (Point radius)
open WordJet (Direction)
open PowerSeries (constantCoeff)
open Lag.Puncture
open Relay.Era.Middle.Reference (pair anchor ends place_first place_second)
open scoped Classical

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {t : F.Tone} {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s j d m : ℕ} {x : X} {z : Site} {δ : ℝ} {T : Finset Signal.Mark} {ξ : Point 2}
    {L : Space Direction →ₗ[Direction] Direction} {a : ℤ} {r u u' : Spacing} {i : Fin 2}

local notation "y" => anchor t j z
local notation "H" => Ratio.distance F j a

theorem convert (h : Pinned t mark U s j x (y + ξ) δ T L)
    (h₀ : δ < radius ξ) (h₁ : δ < radius (ξ-Tile.axis r.val))
    (hd : ⌊r.val/(Signal.step F j).val⌋₊ = d)
    (hu : ⌊u.val/(Signal.step F j).val⌋₊ = H 0)
    (hu' : ⌊u'.val/(Signal.step F j).val⌋₊ = H m)
    (hT : ends z d (H 0) i ⊆ T) (hT' : ends z d (H m) i ⊆ T)
    (hw : constantCoeff (Ratio.weight F mark U s j x a m) ≠ 0) (Y : Space Direction) :
    L (pair y r u i * Y) = Ratio.physical F mark U s j x a m ^ 2 * L (pair y r u' i * Y) := by
  have h₂ : δ < radius (y-(y+ξ)) := by rwa [radius_flip,add_sub_cancel_left]
  have h₃ : δ < radius (y+Tile.axis r.val-(y+ξ)) := by
    rwa [radius_flip,add_sub_add_left_eq_sub]
  have hx := h.change (y,u,i) (y,u',i) rfl rfl h₂
    (by rw [place_first,hu]; exact hT (by simp [ends]))
    (by rw [place_first,hu']; exact hT' (by simp [ends])) hu hu' hw
  have hz := h.change (y+Tile.axis r.val,u,i) (y+Tile.axis r.val,u',i) rfl rfl h₃
    (by rw [place_second,hd,hu]; exact hT (by simp [ends]))
    (by rw [place_second,hd,hu']; exact hT' (by simp [ends])) hu hu' hw
  rw [pair,pair,mul_comm _ Y,mul_comm _ Y,mul_comm (token Direction (y,u,i)),
    ← mul_assoc Y,hx,mul_right_comm Y,hz,pow_two,mul_assoc _ _ (L _),mul_assoc Y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
