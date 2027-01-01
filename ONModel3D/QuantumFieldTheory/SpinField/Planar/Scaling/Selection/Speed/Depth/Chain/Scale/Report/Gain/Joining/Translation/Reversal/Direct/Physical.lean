module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layers

/-! The unrestricted real marked sum on the stopped array equals the physical relay on its exact domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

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

open Turn.Draw.Local (Panel)
open Shield.Final.Frozen (Row line)
open Translation.Packet (packets labels mem_packets)
open Acceleration.Register (support)
open Stress.Fixed.Construction.Mesh.Root

variable (Y : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    {U : ℕ → Finset Site} {N : ℕ} {t : ℝ}
    {f : ℕ → Finset (Finset Site) → Row X₀.F u r → ℝ}
    {T₀ : Finset (Finset Site)} {G : Finset Site → ℂ}

local notation "arr₀" => Y.array (stop N) t (c,some (U 1))

theorem physical (hpref : Y.Prefix c (U 1) N t)
    (hw : ∀ j < N, ∀ i, i ∈ U (j+1) ↔ Block.index 0 m i ∈ U (j+2))
    (h : Pointwise g η (X₀.arc n (curve t)) U N f)
    (h₀ : ∀ T ∈ packets H (labels H U 1), G (Register.support T) = ↑(f 0 T (line q (arr₀ 0))))
    {l : ℕ} (hl : l ≤ N) (ht : T₀ ∈ packets H (labels H U (l+1))) :
    relay m H U G l T₀ = ↑(f l T₀ (line q (arr₀ l))) := by
  let W := fun j => U (j+1)
  have hs := (Y.supported hpref.control W (N := N) hw c).2
  have he := hpref.restricted W hs
  refine h.matching (y := arr₀) (Shield.Final.Frozen.stable_arc X₀ n (curve t)) h₀ ?_ hl ht
  intro j hj X _
  have hh := he j hj X
  dsimp only [W] at hh
  rw [Precision.Circuit.packet_labels g.geometry.positive.le U (j+1)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
