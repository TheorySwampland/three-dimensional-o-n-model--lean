module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Point

/-! Read the complete orbit of the actual channel against one exterior
density. The same stamp supplies the reader, the scalar and the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Filter Finset Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (Step)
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

open Critical MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Covariant Compatible)
open Calibration.Parent.Seed.Width (Preserved)
open Letter.Packet.Sensor (step)
open Mark.Tree (nodes)

variable {r : ℝ} {L : Initial.Layout X.F u r}
    {K : Channel (width m) (A × Tag.Bits)} {T : Reader (A × Tag.Bits)}
    {G : Reference.Source} {μ : FieldLaw 2} {E : Kernel 2} {z t : ℝ}
    {v : Table.Map X.F.Tone} {Z : Field 2 → ℝ}

local notation "T₀" => X.F.put X.o θ.width v

theorem actual (e : Stamp X.h X.m.a X.o v)
    (he : e.L = Grade.law E z) (hi : Mark.Similar e.L)
    (hs : Mobius.Table.Symmetric E) (hm : RepresentsCompactMoments μ E)
    (hμ : Critical.Interaction.Conformal E z)
    (hp : Preserved X v) (hgen : Reference.Generates G μ)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T) (hπ : Spherical.SignedLaw μ)
    (hw : Initial.Admissible X.F θ z)
    (hr : Initial.Moving.Certified L θ z (Y z) T)
    (hf : ∀ B, Full.Step.normalized (bits ρ) θ B →
      Calibration.Gap.Release.Colors X.h T₀ S v B)
    (hz : Tendsto (fun n => (S.action P v)^[n] (P (Y z))) atTop (𝓝 (U v)))
    (ht' : t < 1/2) (W : Slot.Local X.F t) (hZ : MemLp Z 2 μ.toMeasure)
    (hI : Fused X.F u t r (nodes W.val : Set Item) z μ E (marked e z W.val) Z) :
    Track θ X.h.fit.one X.h.upper (Visit.test θ T₀ X.h.fit.one ht' W.val)
      (nodes W.val : Set Item) z μ Z (U v) (fun j => (step z K)^[j] T)
      (fun j => (S.action P v)^[j] (P (Y z))) := by
  have h₁ := Calibration.Gap.invariant e hi
  have h₂ := Spherical.covariance hgen hm hμ
  have h₃ := Initial.Moving.Bounded.of_ordinary L X.h.fit.one X.h.upper
    (Visit.ordinary_stamp e he) hs hw hm (Spherical.products hgen)
  have h₄ := Visit.tested θ T₀ X.h.fit.one ht' W.val
  have h₅ := hI.products (g := L) X.h.fit.one X.h.upper hw h₄
    (printed e he X.h.fit.one ht' W)
  exact trajectory S h₂ θ X.h.fit.one X.h.upper _ T₀ ht' h₁
    (kept X.h.fit.one ht' θ T₀ W) hc hk (bits ρ) v X.h ht hp hK hclear hf hw hr hcov
    hπ h₃ h₄ hZ h₅ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
