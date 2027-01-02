module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Reading

/-! Lower the two already calibrated pins to a scale that clears the current. The full physical ratio is squared and the two positions stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network Density.Graph
open Network.Flow (Frame Sphere Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open PowerSeries (constantCoeff)
open Real (exp)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {F : Frame κ} {t : F.Tone} {N : Tuning κ} {b : Book κ}
    {z : Site} {x : Point 2} {j : ℕ}
    {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s d₀ k l : ℕ} {ξ : X} {i : Fin 2}
    {T : Finset Signal.Mark} {L : Space Direction →ₗ[Direction] Direction}
    {u v : ℤ}

local notation "y₀" => anchor t j z
local notation "δ₀" => 4*(F.period^v/F.ratio.val)
local notation "d₁" => Ratio.distance F j (phase F u) N.apart
local notation "a₀" => phase F (u-N.apart)
local notation "L₀" => localize L (y₀,F.tone u)
local notation "g₀" => localSphere F u v x
local notation "D₀" => Limb.Axis.diagram F N u v i

theorem corrected (h : Limb.Pinned t mark U s j ξ (y₀+x) δ₀ T L)
    (hh : ∃ a : ℤ, F.ends.unit.val = F.period^a)
    (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3)) (ha : Flow.Room.Ample F N F.bound)
    (h₀ : 4*F.period^v ≤ QFTInfra.Foundation.radius x)
    (h₁ : 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis (F.tone u).val))
    (hr : ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀)
    (hT : extra F N j z d₀ i u v ⊆ T)
    (hw : constantCoeff (Ratio.weight F mark U s j ξ a₀ (u-v).toNat) ≠ 0)
    (l : ℕ) (c : κ) :
    response b F N L₀ u v x i l c =
      Ratio.physical F mark U s j ξ a₀ (u-v).toNat ^ 2 *
        Limb.grow F (Limb.observation b F L₀) (Reconcile.Dynamic.dual b L₀) D₀ g₀ l c := by
  have hb : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have hn : δ₀ < 4*F.period^v := mul_lt_mul_of_pos_left
    (div_lt_self (zpow_pos F.period_pos v) hb) (by norm_num)
  obtain ⟨ho,hq⟩ := Finset.union_subset_iff.mp hT
  have ho' : ends z d₀ (Ratio.distance F j a₀ 0) i ⊆ T := by
    rwa [fine_distance]
  rw [← hr] at ho' hq
  rw [response,← local_read,Limb.Axis.gauge (N := N) (u := u) (v := v)
    h hh i (hn.trans_le h₀) (hn.trans_le h₁) ho' hq hw,local_read]
  exact congrArg (_ * ·) (Limb.Axis.reading hf h₀ h₁ hp ha b L₀ i l c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
