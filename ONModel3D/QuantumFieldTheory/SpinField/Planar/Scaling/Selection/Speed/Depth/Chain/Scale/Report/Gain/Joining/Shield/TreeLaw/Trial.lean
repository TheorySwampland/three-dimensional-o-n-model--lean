module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Compact

/-! Install the actual calibrated rows on the finite pixel trials.
Across the inner limit only the hidden angular region and the
sensor depth vary. All projected node names remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw


open Filter
open Physical.Window (region shortRows Available)
open Experiment (Pixels)
open Experiment.Layout (forest)
open Recovery.Layer.Band.Tree (child)
open scoped Topology

variable {T : Translation.Tilt (Word B m)} {τ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (R N : ℕ) (depth : ℕ → ℕ) (H : Word B m → Law B) (K : Rules B m)


abbrev charts (T : Translation.Tilt (Word B m)) (R N : ℕ) :=
  forest m (T.zone ∪ box R) ∅ N

def samples (i : ℕ) := (p i).trial σ h ht R N (depth i)

def areas (T : Translation.Tilt (Word B m)) (i : ℕ) := (p i).region m (T.zone ∪ box R) (depth i)

local notation "L₀" => charts T R N
local notation "Λ" => areas p R depth T

def privateRows (i : ℕ) : Experiment.Rows ((region L₀ (Λ i)).grow (depth i + 1)) B :=
  ((samples p σ h ht R N depth i).restart H K).rows

local notation "v" => privateRows p σ h ht R N depth

omit [MeasurableSingletonClass B] in
theorem install (i : ℕ) : Installs H K (v H K i) (depth i) :=
  installed (samples p σ h ht R N depth i) H K

theorem unpriced (ρ : Tier.Route B (Word B m)) (i : ℕ) :
    Unpriced ρ (v ρ.kernel K i) (depth i) :=
  fun _ hi _ _ => (install p σ h ht R N depth ρ.kernel K i).1 _ hi.le _

theorem available (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (hχ : 0 ≤ χ) (hu : χ ≤ 1)
    (j a : ℕ) (c ε : ℝ) :
    ∀ᶠ i in atTop, Available hν t atTop L₀ Λ depth (v ρ.kernel K) (chartPrice h ht R N) j a c ε χ i :=
  Window.available hν t _ _ Experiment.Layout.forest_separate (fun _ hx => hx) hχ hu
    (.of_forall (unpriced p σ h ht R N depth K ρ)) j a c ε

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
