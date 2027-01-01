module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.PricedLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FullLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Probes

/-! Keep the exact pixels and the deterministic depth of each finite trial when passing from the fine row limits to the priced sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (System)
open Carrier.Spin.Joint (Accompanies)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {β : Group3 →* Equiv.Perm A} {V W : Reader A} {K : Channel (width m) A}
    {κ η τ δ B : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {w : ℕ → Letters A} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    (d : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone)
    (σ : SpinConfiguration 2) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

structure Panel (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ)
    (β : Group3 →* Equiv.Perm A) (r : Carrier.Tier.Route A (Word A m)) (κ η : ℝ)
    (d : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone)
    (u : Decoder Index A) (σ : SpinConfiguration 2)
    (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ) (D : ℕ × ℕ → ℕ)
    (a : ℕ × ℕ → Pixels A) (x : ∀ j, Profile ν r κ η (D j)) : Prop where
  boxes : Profile.Boxes (Pixels.samples a σ h ht s D) x F₀
  axis : Profile.OnAxis (Pixels.samples a σ h ht s D) x F₀ L
  prior : Sample.Prior (Pixels.samples a σ h ht s D) ν r.kernel T
  full : Whole (Pixels.samples a σ h ht s D) ν r.kernel T s
  inner : ∀ᶠ n in atTop, ∀ j : ℕ, InnerLimit ν Q
    (fun i => Pixels.samples a σ h ht s D (n,i)) r.kernel (finer Δ m (j+2) (d n) u)
    (Pixels.rawSites m ((T n).zone ∪ box (s n)) j) j
  rotations : ∀ g U, ∀ᶠ j in F₀, (Pixels.samples a σ h ht s D j).Symmetry β r.kernel g U

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
