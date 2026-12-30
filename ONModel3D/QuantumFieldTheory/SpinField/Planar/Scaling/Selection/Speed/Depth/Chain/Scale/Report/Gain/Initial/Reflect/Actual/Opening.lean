module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Base

/-! The two inputs for the first spatial power, with a common smallness threshold before the alphabet. -/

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

def Outcome (l : Filter ℕ) (w : ℕ → ℝ) (h : ℕ) (p q : ℕ → ℤ → Letters A) : Prop :=
  ThinWindow l w h p q ∧ ∃ τ > (0:ℝ), Initial l w h p q τ

/-- The order of all choices in the covering and washing argument. -/
def OpeningAt (ν : ProbabilityMeasure Ω) (δ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {r : Route A (Word A m)} {η κ α D : ℝ},
    1 ≤ m → 0 < η → η ≤ δ → 0 < κ → 0 < α → 0 < D →
    Reflect.Source.Archive ν r η κ α D ∧
    ∀ {e : A ≃ A} {l : Filter ℕ} {w : ℕ → ℝ} {h : ℕ} {p q : ℕ → ℤ → Letters A},
      PositiveScale l w → Opening.Access ν r η κ α D e l w h p q → ThinWindow l w h p q →
      Outcome l w h p q

theorem opening_at (hν : IsFreeBoundaryState betaChi ν) : ∃ δ > (0:ℝ), OpeningAt ν δ := by
  obtain ⟨δ₁,h₁,hA⟩ := Reflect.Source.archive hν
  obtain ⟨δ₂,h₂,hB⟩ := Gain.opening hν
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro A _ _ _ _ m r η κ α D hm hη hδ hκ hα hD
  refine ⟨hA hm (hδ.trans (min_le_left _ _)) hκ hα hD,?_⟩
  intro e l w h p q hw ha ht
  exact ⟨ht,hB r e hm hη (hδ.trans (min_le_right _ _)) hκ hα hD hw ha ht⟩

/-- The running right trajectory accepts the following physical level
or any stationary trajectory prepared with the common positive route. -/
def Answers (K : Channel (width m) A) (β : Group3 →* Equiv.Perm A) (r : Route A (Word A m))
    (κ : ℝ) (l₀ : Filter ℕ) (z : ℕ → Letters A) (F : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  ∀ {l : Filter ℕ} {w : ℕ → ℝ}, PositiveScale l₀ w → Reserve l₀ w → l ≤ l₀ →
    ∀ h : ℕ,
      let q := Report.layers z
      let g := family β (spreadLayers F)
      (NearBound l w h (fun i => q (i+1)) q (fun i => g (i+1)) g →
        Outcome l w h (fun i => q (i+1)) q) ∧
      ∀ {α D : ℝ} {p : ℕ → Letters A} {f : ℕ → ∀ j, Word A j → ℝ}, 0 < α → 0 < D →
        Standing β K r κ α D l w h p f →
        NearBound l w h (fun i _ => p i) q (family β (fun i _ => f i)) g →
        Outcome l w h (fun i _ => p i) q

theorem Path.answers (X : Path P β hk l₀ L z T F) (hm : 1 ≤ m) (hl₀ : l₀ ≤ atTop)
    (hv : Intervals P.ν l₀ m L P.b P.W) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a)
    (ho : OpeningAt P.ν δ) (hη : 0 < η) (hδ : η ≤ δ) (hκ : 0 < κ)
    (hr : r.kernel = Meet.Terminal.rule hk 0)
    (hx : ∀ {l : Filter ℕ} {w : ℕ → ℝ}, PositiveScale l₀ w → Reserve l₀ w → l ≤ l₀ →
      ∀ t h : ℕ, Opening.Moving P.ν r η κ (β Trace.half) l w h (fun i => Report.layers z (i+t))) :
    Answers K β r κ l₀ z F := by
  intro l w hw hu hl h q g
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  obtain ⟨Y⟩ := X.lane hm hv hw hu hl hl₀ 0 h
  have hq := hx hw hu hl 0 h
  constructor
  · intro hs
    obtain ⟨Z⟩ := X.lane hm hv hw hu hl hl₀ 1 h
    obtain ⟨ha,hh⟩ := ho (r := r) hm hη hδ hκ one_pos one_pos
    obtain ⟨hacc,hthin⟩ := moving_window Z Y hw' hm h₀ ha (hx hw hu hl 1 h) hq hs
    exact hh hw' hacc hthin
  intro α D p f hα hD hp hs
  obtain ⟨ha,hh⟩ := ho (r := r) hm hη hδ hκ hα hD
  obtain ⟨hacc,hthin⟩ := stationary_window Y hw' hm h₀ hκ hr ha hp hq hs
  exact hh hw' hacc hthin

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
