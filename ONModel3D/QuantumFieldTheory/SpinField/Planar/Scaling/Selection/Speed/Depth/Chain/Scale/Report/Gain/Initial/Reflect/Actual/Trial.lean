module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source

/-! The genuine finite-level source supplies each one-sided trial with the same constants along the trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D b W q d : ℝ} {m L a k : ℕ} {R : Spacing} {U : Set (FieldLaw 2)}

open Reference Carrier Readout
open Reflect.Window (Lane Features atTime scale Admits)
open Shape (Physics Request Stock)
open Reflect.Source (Meter)
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet (PositiveScale)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {hk : Meet.Mixing.Interior K}
    {P : Physics} {l l₀ : Filter ℕ} {w : ℕ → ℝ}
    {y u σ G η κ ε : ℝ} {h B t r₀ : ℕ} {s : Request P B y u ε}
    {z : ℕ → Letters A} {F : ℕ → ∀ r, Word A r → ℝ}
    {T : ∀ i, Sensor A 0 (Chain.radius m L i)}

open Carrier.Spin.Drive (family spreadLayers atLevel)
open Feedback (NearBound)
open Carrier.Tier (Route)
open Reflect.Window (Standing moving_window stationary_window)

variable {δ : ℝ} {r : Route A (Word A m)}

theorem factory (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {β : Group3 →* Equiv.Perm A} {m L : ℕ} {K : Channel (width m) A} {l₀ : Filter ℕ}
      {z : ℕ → Letters A} {T : ∀ i, Sensor A 0 (Chain.radius m L i)}
      {η κ : ℝ} (P : Physics) (hk : Meet.Mixing.Interior K), P.ν = ν →
      0 < m → l₀ ≤ atTop → 0 < κ → κ ≤ 1 → η ≤ δ → (∀ i, Homogeneous (z i)) →
      (∀ᶠ i in l₀, Reported ν (z i) (T i) κ η ∧ Spin.Covariant β (reader (T i))) →
      ∀ E : ℕ → Prop, (∀ᶠ i in l₀, E i) →
      (∀ a k : ℕ, (∀ i, a ≤ i → i < a+(k+1) → E i) →
        (T (a+(k+1))).read = (Tree.iterate (Meet.Terminal.rule hk) (T a) k).output.read) →
      Nonempty (Path P β hk l₀ L z T (atLevel ν z T)) := by
  obtain ⟨δ,hδ,htrial⟩ := layers_trial hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ β m L K l₀ z T η κ P hk hP hm ht hκ hκ' hη hh hr E hE he
  subst ν
  obtain ⟨B,_,hB⟩ := Tier.readings hν hS hp hw hs hm L
  obtain ⟨C,hC,J,c,hc,hu⟩ := htrial κ hκ hκ' B
  let t : Meter := ⟨64,64,C,J,c,hC,hc⟩
  refine ⟨⟨t,κ,η,E,hE,?_,he⟩⟩
  have hlate := ((radius_top hm L).eventually (eventually_ge_atTop 1)).filter_mono ht
  filter_upwards [hr,hlate] with i hi hl
  refine ⟨hi.1,hi.2,hh i,?_⟩
  rw [atLevel,Tier.fixed_eq hi.1]
  intro ℓ m r n R hℓ hm' hn hR
  have hm₀ : 64*ℓ^4 ≤ m := by
    change 64*(ℓ:ℝ)^4 ≤ (m:ℝ) at hm'
    exact_mod_cast hm'
  exact hu hi.1 hη hl (hh i) (hB i) ℓ m r n R hℓ hm₀ hn hR

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
