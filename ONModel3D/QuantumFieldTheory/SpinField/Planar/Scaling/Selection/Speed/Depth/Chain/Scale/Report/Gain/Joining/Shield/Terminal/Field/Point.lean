module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Palette
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Kernel

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Ordinary
import Mathlib.Tactic.NormNum

/-! At a fixed sample, start with its genuine projected magnetic reader and take the limit of the original channel. Every finite pattern then has its measured frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Filter Finset Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (Step vacuum)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Recovery
open Critical.Interaction (Kernel UnitTwoPoint)
open scoped Topology Classical

variable {κ A Θ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [Fintype Θ] {Q : FieldLaw 2} {Δ p d u σ : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {θ : Wide}
    (X : Supply κ Q Δ p d u θ)
    {m k : ℕ} (S : Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (ρ : Group3 →* Equiv.Perm A)
    {Y : ℝ → A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}

local notation "P" => Initial.Orbit.project (F := X.F) (u := u) (bits ρ)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Critical MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Covariant Compatible)
open Calibration.Parent.Seed.Width (Preserved)

variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {r : ℝ} {L : Initial.Layout X.F u r}
    {K : Channel (width m) (A × Tag.Bits)} {T : Reader (A × Tag.Bits)}
    {G : Reference.Source} {B : Reference.Table (A × Tag.Bits)}
    {μ : FieldLaw 2} {ν : Letters (A × Tag.Bits)}
    {E : Kernel 2} {z : ℝ} {v : Table.Map X.F.Tone}

local notation "T₀" => X.F.put X.o θ.width v

include X in
theorem reader_width : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) X.h.lower

theorem point_frequency (e : Stamp X.h X.m.a X.o v)
    (he : e.L = Grade.law E z) (hi : Mark.Similar e.L)
    (hs : Mobius.Table.Symmetric E) (hm : RepresentsCompactMoments μ E)
    (hμ : Critical.Interaction.Conformal E z)
    (hp : Preserved X v) (hreal : Realization K T G B μ ν)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T) (hπ : Spherical.SignedLaw μ)
    (hw : Initial.Admissible X.F θ z)
    (hY : ∑ a, Y z a = vacuum X.F u θ)
    (hr : Initial.Moving.Certified L θ z (Y z) T)
    (hf : ∀ Z, Full.Step.normalized (bits ρ) θ Z →
      Calibration.Gap.Release.Colors X.h (T₀) S v Z)
    (hz : Tendsto (fun n => (S.action P v)^[n] (P (Y z))) atTop (𝓝 (U v)))
    (t : Letter.Pattern (A × Tag.Bits)) :
    Cylinder.read X.h.fit.one X.h.upper θ (T₀) (X.F.slice (T₀) θ.width)
      (Cylinder.alphabet X.h.fit.one (Precision.Visit.reader_width X) X.h.upper θ (U v) t) =
      Letter.frequency ν t := by
  have h₁ := Calibration.Gap.invariant e hi
  have h₂ := Spherical.covariance hreal.magnetic hm hμ
  have h₃ := measured_projection X.h.fit.one X.h.upper θ (T₀) T hw hr hcov hπ
    (ordinary_stamp e he) hs hm (Spherical.products hreal.magnetic)
  have h₄ : Full.Step.normalized (bits ρ) θ (P (Y z)) :=
    ⟨Calibration.Stationary.project_total _ hY,Initial.Orbit.idempotent _ _⟩
  exact live_frequency S h₂ θ X.h.fit.one X.h.upper (T₀) h₁ hc hk (bits ρ) v X.h hreal ht
    (Precision.Visit.reader_width X) hp hK hclear hf h₄ h₃ hz t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
