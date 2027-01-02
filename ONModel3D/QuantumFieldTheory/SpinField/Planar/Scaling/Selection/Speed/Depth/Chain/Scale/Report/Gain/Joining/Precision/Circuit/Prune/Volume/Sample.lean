module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Actual
import Mathlib.Tactic.Linarith

/-! Choose the neighborhood of attraction before the field, the spectator,
and its exterior density. The iterates use the exponent of the stamp. -/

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

theorem sample (sp : Spectrum Q Δ) (g : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hg : Δ+4*σ < 3/2)
    (hl : Placement.loss X.F θ.val ≤ σ)
    (ho : S.op = X.replacement g sp k) (hmark : S.mark = Tag.mark)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T)
    (ha : AnalyticAt ℝ Y Δ)
    (hr : ∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified L θ z (Y z) T)
    (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base, ∀ e : Stamp X.h X.m.a X.o v,
      X.Magnetic σ k v e → Preserved X v →
      ∀ {E : Kernel 2} {z : ℝ}, e.L = Grade.law E z →
      Mobius.Table.Symmetric E → UnitTwoPoint E z → Critical.Interaction.Conformal E z →
      ∀ {G μ}, Reference.Generates G μ → Spherical.SignedLaw μ →
        RepresentsCompactMoments μ E →
      ∀ {t : ℝ} (ht' : t < 1/2) (W : Slot.Local X.F t) {Z : Field 2 → ℝ},
        MemLp Z 2 μ.toMeasure →
        Fused X.F u t r (nodes W.val : Set Item) z μ E (marked e z W.val) Z →
        Track θ X.h.fit.one X.h.upper (Visit.test θ (X.F.put X.o θ.width v) X.h.fit.one ht' W.val)
          (nodes W.val : Set Item) z μ Z (U v) (fun j => (step z K)^[j] T)
          (fun j => (S.action P v)^[j] (P (Y z))) := by
  have hσ := g.positive
  have h₀ := Visit.palette X S ρ sp g hd (by linarith only [hg,hσ]) ho hmark ha hA
  filter_upwards [h₀] with v hv e he hp E z hL hs hunit hμ G μ hgen hπ hm t ht' W Z hZ hI
  have he' : Mark.Agrees e.L E z := by rw [hL]; exact Grade.law_agrees E z
  obtain ⟨hd₀,hz,hf⟩ := hv e he he' hs hunit
  have hw : Initial.Admissible X.F θ z :=
    ⟨Δ,σ,hl,by linarith only [sp.positive,hσ],by linarith only [hg,hσ],hd₀⟩
  exact actual X S ρ e hL he.similar hs hm hμ hp hgen ht hc hk hK hclear
    hcov hπ hw (hr z hd₀) hf hz ht' W hZ hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
