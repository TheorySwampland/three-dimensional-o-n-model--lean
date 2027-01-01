module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Samples

/-! Build all physical trials from the selected axis and the remote chart
measurements. Their central coverage and the depth estimates then follow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Critical
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped child)
open Translation (Tilt)
open Translation.Placement (ancestor)
open Profile (Aligned)
variable {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest}
    {w : ℕ → Letters A} {L : ℕ} {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {d : ℕ × ℕ → ℕ} {o k : ℕ → ℕ → ℕ} {s : ℕ → ℕ}
    {c : ∀ j, Profile ν r κ η (d j)}
    {τ δ D : ℝ} {T : ℕ → Tilt (Word A m)}
    {h : ∀ n, (T n).Disk δ D} {ht : |τ| < δ}

namespace Reading

variable (q : ∀ j : ℕ × ℕ, Pixels.Patch A (ancestor m (d j+2))
    (T j.1).zone (s j.1) (Chain.radius m L (o j.1 j.2))) (σ₀ : SpinConfiguration 2)

def picked (P : ∀ i, Sensor A 0 (Chain.radius m L i)) (h : ∀ n, (T n).Disk δ D)
    (ht : |τ| < δ) :=
  Pixels.samples (fun j => (q j).graft (P (o j.1 j.2)) σ₀) σ₀ h ht s d

variable (h ht)

local notation "u₀" => (picked q σ₀ P h ht)
local notation "height" => (fun n i => i+d (n,i)+1)

theorem Chosen.visits (hx : Chosen ν S p Q L d c w P o k)
    (hs : Tendsto s atTop atTop) :
    Visits ν S p Q L u₀ c w P o (fun _ _ => 0) k height s := by
  refine ⟨hs,hx.steps,.of_forall hx.spans,?_,?_,?_⟩
  · refine .of_forall fun n => .of_forall fun i => ?_
    change 0+d (n,i)+1 ≤ 3*k n i+1
    have := hx.room n i
    omega
  · refine .of_forall fun n => ?_
    filter_upwards [hx.aligned n] with i hi
    exact (q (n,i)).central (P (o n i)) σ₀ (h n) ht (c (n,i)) hi.2.1 hi.2.2.1
  exact .of_forall hx.aligned

set_option maxHeartbeats 800000 in
theorem Chosen.boxes (hx : Chosen ν S p Q L d c w P o k)
    (hs : Tendsto s atTop atTop) (hd : ∀ᶠ n in atTop, Tendsto (fun i => d (n,i)) atTop atTop) :
    Profile.Boxes u₀ c (atTop.curry atTop) := by
  let g := fun j => (q j).graft (P (o j.1 j.2)) σ₀
  refine (hx.visits h ht q σ₀ hs).boxes ?_ (Pixels.fixed g σ₀ h ht s d)
    hd (Pixels.around g σ₀ h ht s d hs)
  intro j
  refine .of_forall fun n => ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  change d (n,i)+1+j ≤ i+d (n,i)+1
  omega

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
