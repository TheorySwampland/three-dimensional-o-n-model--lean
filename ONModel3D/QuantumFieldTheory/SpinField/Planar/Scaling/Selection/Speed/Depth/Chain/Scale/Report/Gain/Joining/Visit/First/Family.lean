module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit

/-! Read the calibrated moment series and the finite table on one stationary parameter set with the fixed detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open Equator.Rigid (normalizedLaw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Spherical.Moment (generate)
open Spherical.Pressure (Calibrated)

variable {d : ℝ} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Speed.Depth.Radial.Magnetic.Trace (TableData table)
open Speed.Depth.Chain.Scale.Cap.Physical (Modes)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open scoped Speed.Depth.Chain.Scale.Nearby

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {c : Letter.Pattern A → ℝ} {Z : (Fin r → ℝ) → Speed.Depth.Chain.Scale.Nearby.TableSpace A}
    {U : Reader A}
local notation "e₀" => s.orthonormalBasis.toBasis.equivFunL
local notation "set₀" => Set.ofPred (fun z : Fin r → ℝ => (fun i => g i z) = 0)
local notation "base₀" => Set.ofPred (fun z : Modes v => (fun i => g i (e₀ z)) = 0)
local notation "src" => fun z : Modes v => Reference.line (generate (y.kernel (e₀ z)))
local notation "rows" => table s.orthonormalBasis.toBasis c Z

theorem sampled_family
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (htab : TableData a.drift
      (subst a.inverse ∘ Letter.Center.Test.words v.estimates s.dynamics.Q) c Z)
    (hΔ : 0 < Δ) (hd : Δ < d) (hw : Initial.Admissible F η d)
    (hQ : Spherical.Base (normalizedLaw Q))
    (hc : ∀ᶠ z in 𝓝[set₀] 0, Critical.Interaction.Conformal (y.kernel z) (y.exponent z))
    (ha : ∀ᶠ z in 𝓝[set₀] 0, Calibrated (normalizedLaw Q) p C (generate (y.kernel z)))
    (hp : Selection.Residue.Prepare.Tests (fun z : Modes v => fun i => g i (e₀ z))
      (fun z => Letter.Stationary.FiniteAt v.K U (generate (y.kernel (e₀ z))) (rows z))) :
    ∃ Φ : Reference.Family v.K a.detector (fun z => fun i => g i (e₀ z)) (fun _ => U) src rows,
      Φ.letter 0 = v.q ∧ ∀ᶠ z in 𝓝[base₀] 0, Reference.Generates (src z) (Φ.field z) ∧
        Spherical.Physical Q p C (src z) (Φ.field z) (y.kernel (e₀ z)) (y.exponent (e₀ z)) ∧
        Spherical.SignedLaw (Φ.field z) := by
  have : FiniteDimensional ℝ (Modes v) := fixedEigen_finite v.system v.orthogonal 3
  have ht : Tendsto e₀ (𝓝[base₀] 0) (𝓝[set₀] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((e₀).continuous.tendsto' 0 0 (map_zero _)).mono_left
      nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  have h := y.qualified hi hg (ht.mono_right nhdsWithin_le_nhds) self_mem_nhdsWithin
    hΔ hd hw hQ (ht.eventually hc) (ht.eventually ha)
  exact htab.signed_family a hi hg hp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
