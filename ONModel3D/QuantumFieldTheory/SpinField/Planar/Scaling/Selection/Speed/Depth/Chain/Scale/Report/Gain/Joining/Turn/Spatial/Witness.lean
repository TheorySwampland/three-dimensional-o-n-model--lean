module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Controlled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Frequency

/-! Use the residue of the very same physical field print to test all words, all one-column replacements and all the inner magnetic templates in the finite rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Packet.Field.Low (Setup)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m (A × Planar.Recovery.Letter.Tag.Bits)} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Recovery (exteriorRead)

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Recovery (Values Agreement observed)

variable {Θ : Type} [Fintype Θ]
    (W₀ : Fields a (Δ+2*σ)) (hf : FieldPrint t W₀ D Y)
    (hd : 3 < d) (hg : Supply.Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3)
    (hj : 0 < j) (hB : X.F.ratio.val^j = (width m:ℝ)) (hk : 0 < k)
    {ρ : Group3 →* Equiv.Perm A} (hρ : v.U.letter = bits ρ)
    (S : Letter.Period.Magnetic.Report.Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (hw : μ.val ≤ S.η.val) (hθ : S.η.val ≤ 1/10)
    (ho : S.op = (X.atWidth S.η hθ).replacement hg sp k)
    (hm : S.mark = Tag.mark) (hclear : 1 < S.clearance)
    (hrow : S.weights.Realizes v.K S.mark S.r)

local notation "ζ" => X.F.widen μ.val S.η.val ∘ (J.move ∘ x)

open Letter.Packet.Sensor (Approaches step)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Reference (Reader)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)

variable {U : Table.Map X.F.Tone → A × Tag.Bits → Slot.Mass X.F u}
    {V₀ : A × Tag.Bits → Slot.Mass X.F u}
    (hU : S.Branch (Initial.Orbit.project (bits ρ)) (Initial.Orbit.project (bits ρ) V₀) U)
    (hp : 0 < u)
    {T : Reader (A × Tag.Bits)} {c : Spacing} {q₀ : ℝ}
    {G₀ : Initial.Layout X.F u q₀}
    (hr : Initial.Represents G₀ S.η Δ V₀ (rebase Q c T))
    (hcov : Letter.Packet.Field.Symmetry.Covariant (bits ρ) (rebase Q c T))
    (hT : ∃ L₀, v.W = rebase Q c L₀ ∧ Letter.Packet.Sensor.Approaches (Q.map fun ω => c.val • ω)
      (fun j => (Letter.Packet.Sensor.step Δ v.K)^[j] T) L₀)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X.F S.η.val ≤ σ)
    (hμ : 0 < μ.val)

open Translation (Tilt)
open Translation.Placement (Outer install)
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (groupedReader)
open Spherical.Atlas (Resolution)
open Chart.Child (clearance word)
open Acceleration.Support (Space)
open Acceleration.Menu (Signal Column)

local notation "A₀" => A × Tag.Bits
local notation "X₀" => X.atWidth μ (hw.trans hθ)

variable {ℓ i₀ j₀ b₀ k₀ R : ℕ} {C T₀ : ℝ}
    {res : Resolution} {d₁ : Spacing} {I : Site → Fin (res.count n)}
    {Z : Tilt (Word (A × Tag.Bits) m)}
    {p₁ : Outer (normalizedLaw Q) (groupedReader v.W Δ m) n R Z.zone}
    {s₁ : Signal (A × Tag.Bits) X.F u Δ σ}
    {h : Slot.Room X.F u S.η (X.F.ratio.val^3)}
local notation "r₃" => Subtype.val (Slot.scale X.F ℓ)

include J hf hd hg hσ hj hB hk hρ hw hθ ho hm hclear hrow hU hr hcov hT hs hl hμ

theorem FieldPrint.trial_witness
    (z : Acceleration.Menu.Column (X.atWidth μ (hw.trans hθ)) s₁ h hw
      (Slot.scale X.F ℓ).val m j₀ i₀ b₀ k₀ C T₀)
    (hi : Flow.Mark.Orbit.Invariant t.book ℝ)
    (hR : s₁.R = S.op) (hm' : S.mark = s₁.mark) (hW : s₁.input b₀ = U S.op.base)
    (hz₀ : Z.zone ⊆ box R)
    (he : Z.base = (install p₁).draw (normalizedLaw Q)) (τ : ℝ)
    (hv : r₃/2 < 1/2)
    (hgap : ∀ d, Chart.Child.clearance X.F r₃ m j₀ i₀ (X.F.ends.inner d))
    (hscale : r₃/(width m:ℝ)*X.F.ratio.val^k₀ = (Slot.scale X.F i₀).val) (hpos : k₀ ≠ 0) :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box R) => Space X.F (r₃/2) r₃ {0}) ℝ,
      Probe.Direct S.η S.protect X.o ℓ hv R O ∧
      Witness (s := s₁) (h := h) (j := j₀) (i := i₀) (b := b₀) (k := k₀)
        X₀ (Meet.Terminal.rule v.interior 0) (word ℓ S.grading S.region.small S.protect S.η
          (s₁.input b₀)) O (fun a => Shrink.push ℓ S.region.small S.protect S.η (s₁.input b₀ a)) Z τ := by
  obtain ⟨x,hx⟩ := FieldPrint.chart t J W₀ hf 0 (fun n hn => (Nat.not_lt_zero n hn).elim)
    hμ (hw.trans hθ)
  let ψ : QuotientRing (Fin r) a.drift 0 →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp
      (UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift 0 a.experiment.zero)
  have hh := FieldChart.observed t J W₀ hf hd hg hσ hj hB hk hρ S hw hθ ho hm hclear hrow hx
    le_rfl ψ
  exact direct_witness X₀ z S W₀ sp hd.le hg hs hl (J.ends.trans t.book_ends) hi
    hj hB hk (hR.trans ho) rfl hm' hh hU hr hcov hT hz₀ he τ hW hv hgap hscale hpos

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
