module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit

/-! Identify the calibrated finite tilt on the same analytic branch used to recover the stationary detector. -/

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

local notation "obs" => Cylinder.observation S.protect hp S.region.small S.η X.o U

open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Radial.Magnetic.Trace (table TableData)
open Calibration.Stationary (Attracts)
open Equator.Rigid (normalizedLaw)
open Chain.Scale.Cap.Physical (Modes)
open scoped Chain.Scale.Nearby

variable {τ : Type} [Fintype τ] {g₁ : τ → (Fin r → ℝ) → ℝ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W₀ o₀ η₀)
    {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {Y₁ : ℝ → A × Tag.Bits → Slot.Mass X.F u}
    {C₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {T₁ : (Fin r → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]

local notation "φ" => fun z : Fin r → ℝ => fun i => g₁ i z
local notation "filt" => 𝓝[Set.ofPred (fun z : Fin r → ℝ => (fun i => g₁ i z) = 0)] 0
local notation "basis" => s.orthonormalBasis.toBasis
local notation "read₀" => rebase Q c T

set_option maxHeartbeats 3100000

include hf hd hσ hj hB hk hρ hθ ho hm hclear hrow hU hcov hs hl
theorem FieldPrint.bridge
    (hE : t.gain.Extends a.drift Y S.η)
    (hdet : Cylinder.Sampled a t.gain.sheet (t.gain.raised Y) S.η
      (fun i => obs i ∘ carry t J S.η S.η))
    (hgen : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g₁)
    (han : ∀ i, AnalyticAt ℝ (g₁ i) 0)
    (htab : TableData a.drift
      (MvPowerSeries.subst a.inverse ∘ Letter.Center.Test.words v.estimates s.dynamics.Q) C₀ T₁)
    (had : Initial.Admissible F₀ η₀ (Δ+σ)) (hreg : Meet.Restart.Regular read₀)
    (hY₁ : AnalyticAt ℝ Y₁ Δ) (hσ₀ : 0 < σ) (hpos : 0 < Δ)
    (hcert : ∀ d, |d-Δ| ≤ σ → Initial.Moving.Certified G₀ S.η d (Y₁ d) read₀)
    (hat : Attracts S (Initial.Orbit.project (bits ρ)) (Initial.Orbit.project (bits ρ) (Y₁ Δ)) U)
    (hconf : ∀ᶠ z in filt, Critical.Interaction.Conformal (V.kernel z) (V.exponent z))
    (hcal : ∀ᶠ z in filt, Spherical.Pressure.Calibrated (normalizedLaw Q) p₁ C (Spherical.Moment.generate (V.kernel z))) :
    Selection.Residue.Prepare.Tests (fun z : Modes v => fun i => g₁ i ((basis).equivFunL z))
      (fun z => Letter.Stationary.FiniteAt v.K read₀
        (Spherical.Moment.generate (V.kernel ((basis).equivFunL z))) (table basis C₀ T₁ z)) := by
  have : FiniteDimensional ℝ (Modes v) :=
    Letter.Packet.Field.Annulus.Symmetry.fixedEigen_finite v.system v.orthogonal 3
  obtain ⟨x,hx,hr₀⟩ := hE.charts a.experiment.zero
  let y₀ := carry t J S.η S.η ∘ x
  have hb : S.op.base = X.F.slice X.o S.η.width := by rw [ho]; rfl
  have hy : AnalyticAt ℝ y₀ 0 := ((carry t J S.η S.η).analyticAt _).comp (hx 0).analytic
  have h₀ : y₀ 0 = S.op.base := by
    rw [hb,show y₀ 0 = carry t J S.η S.η (x 0) from rfl,(hx 0).base,carry_base t J le_rfl]
  have hB₀ := hU.1
  rw [← h₀] at hB₀
  intro ι₁ _ π hπ hπ₀
  refine htab.cylinder_tests (b := basis) (g := g₁) (κ := τ) (κ' := κ)
    (K := v.K) (U := read₀) (M := fun z => Spherical.Moment.generate (V.kernel z))
    (y := y₀) (B := U) (o := X.o) (η := S.η)
    S.protect hp S.region.small hgen han a.experiment.zero hy hB₀
    (fun M t => hdet M x (hx M).analytic (hx M).base (hx M).graded t) ?_ π hπ hπ₀
  have ha₀ := FieldPrint.advances t J W₀ hf hd hg hσ hj hB hk hρ S le_rfl hθ ho hm hclear hrow
    hp hx hgen han
  have ha₁ : ∀ᶠ z in filt, Recovery.Full.Step.Advances S v.K (bits ρ) hp X.o (y₀ z) :=
    eventually_nhdsWithin_iff.mpr ha₀
  let J' := J.atWidth t.result.solution.steady S.η hθ
  have he := Calibration.Parent.Seed.Orbit.read_ordinary t J' V hgen han
    (tendsto_id.mono_left (nhdsWithin_le_nhds :
      (𝓝[{z : Fin r → ℝ | (fun i => g₁ i z) = 0}] 0) ≤ 𝓝 0))
    self_mem_nhdsWithin hconf hf.dual hf.words (hx 0).analytic (hx 0).base hr₀
  have hid : y₀ = J.move ∘ x := by
    funext z
    simp only [y₀,carry,Function.comp_apply,ContinuousLinearMap.comp_apply,Frame.widen,
      Table.relax_self,ContinuousLinearMap.id_apply]
  have htime := hy.continuousAt.tendsto
  rw [h₀] at htime
  refine V.finite_reports hgen han had hreg hcov (X.atWidth S.η hθ).gauge hb
    hY₁ hσ₀ hpos hs hl hcert hat hp htime ha₁ ?_ hconf hcal
  rw [hid]
  exact he

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
