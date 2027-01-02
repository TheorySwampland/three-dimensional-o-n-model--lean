module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Width

/-! Transport the complete orbit to the wider table used for the cost
estimate while retaining the original marked state. -/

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
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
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

local notation "V" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val

include hw in
theorem lifted_track (sp : Spectrum Q Δ) (g : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hg : Δ+4*σ < 3/2)
    (hl : Placement.loss X.F θ.val ≤ σ)
    (ho : S.op = (V).replacement g sp k) (hmark : S.mark = Tag.mark)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T)
    (ha : AnalyticAt ℝ Y Δ)
    (hr : ∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified L θ z (Y z) T)
    (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base, ∀ e : Stamp X.h X.m.a X.o v,
      X.Observed g k v e → Preserved X v →
      ∀ {E : Kernel 2} {z : ℝ}, e.L = Grade.law E z →
      Mobius.Table.Symmetric E → UnitTwoPoint E z → Critical.Interaction.Conformal E z →
      ∀ {G μ}, Reference.Generates G μ → Spherical.SignedLaw μ →
        RepresentsCompactMoments μ E →
      ∀ {t : ℝ} (ht' : t < 1/2) (W : Slot.Local X.F t) {Z : Field 2 → ℝ},
        MemLp Z 2 μ.toMeasure →
        Fused X.F u t r (nodes W.val : Set Item) z μ E (marked e z W.val) Z →
        Track θ X.h.fit.one X.h.upper (Visit.test θ (X.F.put X.o θ.width (w v)) X.h.fit.one ht' W.val)
          (nodes W.val : Set Item) z μ Z (U (w v)) (fun j => (step z K)^[j] T)
          (fun j => (S.action P (w v))^[j] (P (Y z))) := by
  have ht₀ : Tendsto w (𝓝 X.base) (𝓝 (V).base) := by
    rw [← show w X.base = (V).base from X.F.slice_widen X.stable η θ hw]
    exact (w).continuous.tendsto _
  have hf := sample (V) S ρ sp g hd hg hl ho hmark ht hc hk hK hclear hcov ha hr hA
  filter_upwards [ht₀.eventually hf,
    Calibration.Parent.Free.magnetic X hw hθ (σ := σ) (k := k)]
    with v hv hm e he hp E z hL hs hunit hμ G μ hgen hπ hx t ht' W Z hZ hI
  exact hv (Calibration.Parent.Seed.Width.widened X hw hθ e) (hm e he.magnetic)
    (Calibration.Parent.Seed.Width.preserve X hw hθ hp) hL hs hunit hμ hgen hπ hx ht' W hZ hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
