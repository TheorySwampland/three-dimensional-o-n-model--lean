module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Accumulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Rate

/-! The same cubic separation error serves every stationary field, terminal position, word and depth with the prescribed uniform barriers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Filter Reference MeasureTheory
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window Fixed)
open Joining.Division (Coupled Moments)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Meet.Mixing.Private (observe)
open Meet.Mixing (mean)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Letter.Packet.Field (Realizes)
open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Stress (ConformalLaw)
open Joining.Noise (fine mapped)
open Survey (ring thickness)

variable {m t n d k H N : ℕ} {u i : Site}
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {K : Channel (width m) A} {μ : FieldLaw 2}
    {p : Letters A} {U : Reader A} {Δ a δ κ c D e B : ℝ}
    {r : Route A (Word A m)}

theorem wall (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (hr : r.kernel = Meet.Terminal.rule hc 0)
    (he : 0 < e) (hB : 0 ≤ B) (hc' : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, thickness 4 j ≤ span m j →
      ∀ {p : Letters A} {μ : FieldLaw 2} {Δ a κ : ℝ} {U : Reader A},
        ConformalLaw μ Δ → Realizes μ Δ K p U a →
        Joining.Division.Restores μ (fun n => fine Δ n U) → Moments μ →
        Strict p → Fixed m r κ c D p → Joining.Passage.Annular p e B →
        Wall hc μ U (thickness 4 j) (span m j) (Real.exp (-2*(j:ℝ)^3)) := by
  obtain ⟨T,_,h⟩ := rate he hc' hB hD m r.length
  filter_upwards [h] with j hj
  intro hN p μ Δ a κ U hμ hu hR hM hp ha hb
  obtain ⟨hH,ht,hd⟩ := hj
  refine lift hc hμ hu hm hR hM hp (k := (r.length+1)*(T*j^3))
    (Nat.mul_pos (Nat.succ_pos _) (by omega)) hH hN ?_
  intro u n
  exact (accumulate hc hr hp ha hb hD hm ht hH hN n).weaken (hd u hN n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
