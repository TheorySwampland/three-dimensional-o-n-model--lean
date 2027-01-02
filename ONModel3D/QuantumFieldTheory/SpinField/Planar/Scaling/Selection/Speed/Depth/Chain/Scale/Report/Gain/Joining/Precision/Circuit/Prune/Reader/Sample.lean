module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Sample
import Mathlib.Tactic.Linarith

/-! All sufficiently close stamps work with one calibrated column, independently of the field that produced them. -/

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

theorem sample_realization (sp : Spectrum Q Δ) (g : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hg : Δ+4*σ < 3/2)
    (hl : Placement.loss X.F θ.val ≤ σ)
    (ho : S.op = X.replacement g sp k) (hmark : S.mark = Tag.mark)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T)
    (ha : AnalyticAt ℝ Y Δ) (hY : ∀ z, ∑ a, Y z a = vacuum X.F u θ)
    (hr : ∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified L θ z (Y z) T)
    (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base, ∀ e : Stamp X.h X.m.a X.o v,
      X.Magnetic σ k v e → Preserved X v →
      ∀ {E : Kernel 2} {z : ℝ}, e.L = Grade.law E z →
      Mobius.Table.Symmetric E → UnitTwoPoint E z → Critical.Interaction.Conformal E z →
      ∀ {G μ}, Reference.Generates G μ → Spherical.SignedLaw μ →
        RepresentsCompactMoments μ E → ∃ ν B, Realization K T G B μ ν := by
  have hσ := g.positive
  have h₀ := palette X S ρ sp g hd (by linarith only [hg,hσ]) ho hmark ha hA
  filter_upwards [h₀] with v hv e he hp E z hL hs hunit hμ G μ hgen hπ hm
  have he' : Mark.Agrees e.L E z := by rw [hL]; exact Grade.law_agrees E z
  obtain ⟨hd₀,hz,hf⟩ := hv e he he' hs hunit
  have hw : Initial.Admissible X.F θ z :=
    ⟨Δ,σ,hl,by linarith only [sp.positive,hσ],by linarith only [hg,hσ],hd₀⟩
  exact point_realization X S ρ e hL he.similar hs hm hμ hp hgen ht hc hk hK hclear
    hcov hπ hw (hY z) (hr z hd₀) hf hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
