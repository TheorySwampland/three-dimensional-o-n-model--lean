module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Picked

/-! Read all remote charts using the same spacing as the chosen visit.
The terminal and earlier tests use the same pixel supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {u : Decoder Index A} {Y : Reader (Word A m)}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

open Carrier (Reported)
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped)
variable {ι : Type} {F : Filter ι} {κ η : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {O K : ι → ℕ} {w : ℕ → Letters A}

open UniqueCFT.Report (Law)
variable {o k : ℕ → ℕ → ℕ} {J : Finset Index} {a : Decoder Index A}
    {τ δ B : ℝ} {x : ∀ j, Profile ν r κ η (D j)}
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (hd : ∀ n k i, Pixels.Placed m k L i (fun z hz hu => (d n z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Uses a J)

def plates (D : ℕ × ℕ → ℕ) (o : ℕ → ℕ → ℕ) (Δ : ℝ) (j : ℕ × ℕ) :=
  (hd j.1 (D j) (o j.1 j.2)).patch hS ha (axialUnit hν) Δ

variable (σ : SpinConfiguration 2) (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i))
    (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
local notation "u₀" => (picked (plates d hd hν hS ha D o Δ) σ P h ht)

omit [MeasurableSingletonClass A] in
theorem agrees (H : Word A m → Law A) (n i : ℕ) (z : Site) (hz : z ∈ (T n).zone)
    (hu : z ∉ box (s n)) :
    Translation.Placement.Agrees (u₀ (n,i)) H z a Δ (d n _ hz hu).image
      (Translation.Placement.sample hν S m L (o n i+(D (n,i)+1))) :=
  (hd n (D (n,i)) (o n i)).agrees (n := n) hS ha hν (P _) σ (h n) ht H hz hu

omit [MeasurableSingletonClass A] in
theorem assigned (H : Word A m → Law A) (n i : ℕ) (z : Site) (hz : z ∈ (T n).zone) (hu : z ∉ box (s n)) :
    Translation.Placement.Assigned (u₀ (n,i)) z a Δ (d n _ hz hu).image
      (Translation.Placement.sample hν S m L (o n i+(D (n,i)+1))) :=
  (hd n (D (n,i)) (o n i)).assigned (n := n) hS ha hν (P _) σ (h n) ht H hz hu

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
