module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Trend
import Mathlib.Tactic.Positivity

/-! Select records on expanding intervals. The initial choice at a
fixed moment suffices for the matrix limit and for all later inputs. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Available Matched Moments)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Trends padded)
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving)
open Real (exp log)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}

variable {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K : ι → ℕ} {B d D r : ℝ}
    {e : ∀ s, Record I q (a s)} {h : ∀ s j S x, 0 < entries (chain q (a s) j) S x}

structure Bundle (Y : Measurement I ν U β q) (l : Filter ℕ) (G : Filter ι) (a K : ι → ℕ)
    (e : ∀ s, Record I q (a s)) (B d D r : ℝ) : Prop where
  sequence : Spin.Run.Sequence Y l G a K (fun s => (e s).data)
  genuine : ∀ᶠ s in G, Genuine Y (3*K s+1) (e s)
  charged : ∀ᶠ s in G, Charged Y (a s) (3*K s+1) B
  estimates : ∀ᶠ s in G, ∀ h : ∀ j S z, 0 < entries (chain q (a s) j) S z,
    (e s).data.history.Estimates h 2 (3*K s+1) d D r 1

def Prepared (Y : Measurement I ν U β q) (l : Filter ℕ) (B : ℝ) : Prop :=
  Uniform Y B ∧ ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ r ∈ Set.Ioo (0:ℝ) 1,
    ∀ {ι : Type} {G : Filter ι} {a K : ι → ℕ}, Tendsto K G atTop → Spin.Drive.Spans l G a K →
      ∃ e : ∀ s, Record I q (a s), Bundle Y l G a K e B d D r

theorem prepare (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {U : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
      {q : ℕ → Letters A} (Y : Measurement I ν U β q) {l : Filter ℕ} {B : ℝ},
      1 ≤ m → 0 < B → Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 →
      Available Y l → Bounded Y l B → Prepared Y l B := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := record I hν hH hp
  obtain ⟨δ₂,hδ₂,h₂⟩ := uniform I hν hH hp
  obtain ⟨δ₃,hδ₃,h₃⟩ := Spin.Run.moments I hν hH hp
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro A _ _ _ _ m U β q Y l B hm hB hδ hη ha hb
  obtain ⟨h₀,hδ⟩ := le_min_iff.mp hδ
  obtain ⟨d,hd,D,hD,r,hr,h₁⟩ := h₁ Y hm h₀ hη
  refine ⟨h₂ Y hm hB (hδ.trans (min_le_left _ _)) hη,d,hd,D,hD,r,hr,?_⟩
  intro ι G a K hK hs
  have hactive := ha hs
  choose! e he using fun s (h : Active Y (a s) (3*K s+1)) => h₁ h
  have hg := hactive.mono fun s h => (he s h).1
  exact ⟨e,⟨hK,hs,h₃ Y (hδ.trans (min_le_right _ _)) hη,hactive,
    hg.mono fun _ h => h.recorded⟩,hg,hb.charged hs,hactive.mono fun s h => (he s h).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
