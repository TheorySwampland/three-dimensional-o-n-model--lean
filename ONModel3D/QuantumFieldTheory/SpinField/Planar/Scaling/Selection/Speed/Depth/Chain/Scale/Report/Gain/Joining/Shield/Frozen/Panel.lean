module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Support

/-! The genuine stopped initial curve and its support theorem supply every row equation in the frozen history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Turn.Draw.Local (Panel)
open Translation.Packet (Reading)
open Fair (SlotIndex)
open Direct (Exact)

variable {F₀ : Panel X₀ z g o hp curve M P D} {c : Inputs o} {N : ℕ} {t : ℝ}
    {U : ℕ → Finset Site} {M₀ : Finset Site} {b₀ : Reading}
    {J : Finset SlotIndex → View X₀.F u r → ℝ}

local notation "Y" => F₀.array (stop N) t (c,some (U 1))

theorem panel (hp₀ : F₀.Prefix c (U 1) N t)
    (hu : ∀ l < N, ∀ i, i ∈ U (l+1) ↔ index 0 m i ∈ U (l+2))
    (hf : Measured X₀.F u r m H U M₀ N J)
    (he : Compatible g η (X₀.arc n (curve t)) U M₀ N J)
    (h₀ : Fair.Matches H U (t:ℂ) (registered q (Y) J) 0 M₀ ∅ b₀) :
    Exact m H U (t:ℂ) N M₀ b₀ (registered q (Y) J) := by
  let W := fun l => U (l+1)
  have hs := (F₀.supported hp₀.control W hu c).2
  have hl := hp₀.restricted W hs
  refine ⟨h₀,?_⟩
  intro l hℓ M' L hr v hv ha
  refine move g η (X₀.arc n (curve t)) (stable_arc X₀ n (curve t)) hℓ ?_ hf he hr hv ha
  intro X _
  have hX := hl l hℓ X
  dsimp only [W] at hX
  rw [Precision.Circuit.packet_labels g.geometry.positive.le U (l+1)] at hX
  exact hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
