module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Compare
import Mathlib.Tactic.Linarith

/-! Pass the uniform prediction to bounded field observables. Both approximate tests use the same depth and the same terminal report. -/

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

def Wall (hc : Meet.Mixing.Interior K) (μ : FieldLaw 2) (U : Reader A) (H N : ℕ) (δ : ℝ) :=
  ∀ (t : ℕ) (u : Site) (X Z : Field 2 → ℝ),
    Measurable[info (cube m t (H/4) u)] X → (∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) →
    Measurable[info (exterior m t H N u)] Z → (∀ᵐ ω ∂μ.toMeasure, |Z ω| ≤ 1) →
    ∀ ε > (0:ℝ), Weak μ.toMeasure (fun ω => branch hc (ring u H) t (U.sensor.read ω))
      X Z (δ + ε)

set_option maxHeartbeats 900000 in
theorem lift (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hu : Realizes μ Δ K p U a) (hm : 1 ≤ m)
    (hr : Joining.Division.Restores μ (fun n => fine Δ n U)) (hM : Moments μ)
    (hp : Strict p) (hk : 1 ≤ k) (hH : 16*k ≤ H) (hN : H ≤ N)
    (hs : ∀ (u : Site) (n : ℕ),
      Forecast (table p hp (canvas m (envelope H N u) n)) (tree hc (rim_subset H N u) n)
        (expanded m k n (H/4) u) (remote m k n H N u) δ) :
    Wall hc μ U H N δ := by
  obtain ⟨ρ,hρ,hc'⟩ := Joining.Division.couple μ (fun n => fine Δ n U)
  intro t u X Z hX hx hZ hz ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨n,hn,hn'⟩ := ((extent_growth hm).eventually
    ((approximate hc' hr hM hX hx he).and (approximate hc' hr hM hZ hz he))).exists
  let l := t+1+(n+1)
  let V := canvas m (envelope H N u) l
  obtain ⟨f,hF,hf,hf'⟩ := hn (expanded m k l (H/4) u) V (fun _ hi => inner_site k hi)
    (interior_subset hm hk hH hN)
  obtain ⟨g,hG,hg,hg'⟩ := hn' (remote m k l H N u) V (fun _ hi => outer_site k hi)
    (exterior_subset hm hk hH)
  have hd := (mapped hμ (extent m n) U).trans hu.draw
  have he' := fixed_tree hc hμ hu (rim_subset H N u) t n
  have h₁ : Limited μ.toMeasure X := ⟨hX.mono (info_le _) le_rfl,hx⟩
  have h₂ : Limited μ.toMeasure Z := ⟨hZ.mono (info_le _) le_rfl,hz⟩
  have hfine := compare hc' hd h₁ h₂ he.le hF hf hf' hG hg hg'
    (tree_contracts hc _ _) he' hp (hs u l)
  rwa [show 3*(ε/3) = ε by ring] at hfine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
