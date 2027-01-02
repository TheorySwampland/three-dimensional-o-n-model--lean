module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.ProjectedInitial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Kernel

/-! Read the initial calibrated law, its genuine finite iterates and the attracting branch before invoking reflection positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Slot (Mass)
open Report (Step Active Mode)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ}
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}

local notation "prj₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "obs" => Cylinder.observation S.protect

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reference (entries Letters Reader Tilt Translation line)
open Letter.Period.Magnetic.Cylinder (cylinder)

variable {hp : 0 < u} [MeasurableSpace A] [MeasurableSingletonClass A]
    {x : Table.Map F.Tone} {V W : A → Mass F u}

local notation "panel" => cylinder S.protect hp S.region.small S.η o x

variable {Ω : ℕ → Type} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}
    {U : Reader A} {μ : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)} {L : SpinTest 2 → ℝ}

open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Letter.Packet.Field.Symmetry (Covariant)
open Critical
variable {q d : ℝ} {G : Initial.Layout F u q} {J : Interaction.Kernel 2}

theorem Advances.driven (h : Advances S K ρ hp o x)
    (hT : Tilt.Calibration T p L) (hr : Meet.Restart.Regular U)
    (hc : Covariant ρ U) (hw : Initial.Admissible F S.η d)
    (hV : Initial.Moving.Certified G S.η d V U)
    (hx : Precision.Probe.Ordinary S.η (F.put o S.η.width x) J d)
    (hs : Mobius.Table.Symmetric J) (hk : Interaction.Conformal J d)
    (hm : ∀ μ, Reference.Generates (line L) μ →
      RepresentsCompactMoments μ J ∧ Spherical.SignedLaw μ)
    (hW : Tendsto (fun k => (S.action prj₀ x)^[k] (prj₀ V)) atTop (𝓝 W)) :
    Letter.Stationary.FiniteAt K U L (panel W) := by
  obtain ⟨μ,hg,_⟩ := hT.trials.realize
  obtain ⟨hμ,ho⟩ := hm μ hg
  have hconf := Spherical.covariance hg hμ hk
  have ht := (Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.symmetries hg hconf ho).1
  have h₀ := Precision.Visit.projected_initial hconf S.protect hp S.region.small S.η o U
    hw hV hc ho hx hs hμ (Spherical.products hg)
  have hv : normalized ρ S.η (prj₀ V) :=
    ⟨(hV.projected hc ho).total,Initial.Orbit.idempotent _ _⟩
  exact h.finite hv hT ht hg hr h₀ hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
