module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Conversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Diagram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Size

/-! Both true reference legs change unit together. The product
therefore carries the square of the same actual lattice ratio,
independent of the color and of the inserted current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow
open Network.Flow.Mark (Space Leg token)
open Selection.Reference (Expansion)
open QFTInfra.Foundation (Point radius)
open WordJet (Direction)
open PowerSeries (constantCoeff)
open Lag.Puncture
open Relay.Era.Middle.Reference (pair anchor phase ends place_first place_second)
open scoped Classical

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {t : F.Tone} {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s j : ℕ} {x : X} {z : Site} {δ : ℝ} {T : Finset Signal.Mark} {ξ : Point 2}
    {L : Space Direction →ₗ[Direction] Direction} {u v : ℤ} {N : Tuning κ}

def time (F : Frame κ) (N : Tuning κ) (u : ℤ) := Relay.Era.Middle.Reference.phase F (u-N.apart)

theorem scale (F : Frame κ) (u : ℤ) (n : ℕ) :
    F.tone u * F.finer n = F.tone (u-n) := by
  refine Subtype.ext ?_
  change F.period^u * (F.period^n)⁻¹ = F.period^(u-(n:ℤ))
  rw [sub_eq_add_neg,zpow_add₀ F.period_pos.ne',zpow_neg,zpow_natCast]

local notation "y" => anchor t j z
local notation "r" => F.tone u
local notation "d" => ⌊Subtype.val (F.tone u) / Subtype.val (Signal.step F j)⌋₊
local notation "H" => Ratio.distance F j (Axis.time F N u)
local notation "m" => Int.toNat (u-v)

set_option maxHeartbeats 900000 in
theorem gauge (h : Pinned t mark U s j x (y + ξ) δ T L)
    (hh : ∃ a : ℤ, F.ends.unit.val = F.period^a) (i : Fin 2)
    (h₀ : δ < radius ξ) (h₁ : δ < radius (ξ-Tile.axis (F.tone u).val))
    (ho : ends z d (H 0) i ⊆ T) (hf : ends z d (H m) i ⊆ T)
    (hw : constantCoeff (Ratio.weight F mark U s j x (Axis.time F N u) m) ≠ 0)
    (Y : Space Direction) :
    L (pair y r (r * F.finer N.apart) i * Y) =
      Ratio.physical F mark U s j x (Axis.time F N u) m ^ 2 *
        L (pair y r (r * unit F N u v) i * Y) := by
  let a := r * F.finer N.apart
  let a' := r * unit F N u v
  have ha : ⌊a.val/(Signal.step F j).val⌋₊ = H 0 := by
    rw [show a = _ from scale F u N.apart]
    exact Relay.Era.Middle.Reference.original_size hh j _
  have ha' : ⌊a'.val/(Signal.step F j).val⌋₊ = H m := by
    have he : a' = F.tone (u-N.apart) * F.finer m := by
      rw [← scale]
      exact Subtype.ext (mul_assoc _ _ _).symm
    rw [he]
    exact Relay.Era.Middle.Reference.size hh j _ _
  exact Axis.convert h h₀ h₁ rfl ha ha' ho hf hw Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
