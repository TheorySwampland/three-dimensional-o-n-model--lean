module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Columns

/-! The same generated law and normalized kernel provide both the stationary columns and their weak convergence. -/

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

open Planar.Recovery.Letter

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m (A × Tag.Bits)}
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

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {c : Letter.Pattern (A × Tag.Bits) → ℝ} {Z : (Fin r → ℝ) → Speed.Depth.Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {U : Reader (A × Tag.Bits)}
local notation "e₀" => s.orthonormalBasis.toBasis.equivFunL
local notation "set₀" => Set.ofPred (fun z : Fin r → ℝ => (fun i => g i z) = 0)
local notation "base₀" => Set.ofPred (fun z : Modes v => (fun i => g i (e₀ z)) = 0)
local notation "src" => fun z : Modes v => Reference.line (generate (y.kernel (e₀ z)))
local notation "rows" => table s.orthonormalBasis.toBasis c Z

open NonGaussian (betaChi)
open Equator.Rigid (Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart (Columns columns_of_family)
variable {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    {sp : Spectrum Q Δ} {b : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {L : ℝ} {B : ℕ}

theorem sampled_columns
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hΔ : 0 < Δ) (hd : Δ < d) (hw : Initial.Admissible F η d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : ψ ≠ 0)
    (hm : Measured ν S ψ) (hQ : Q ∈ clusterLaws ν S ψ)
    (hL : 4096 ≤ L) (hB : 1 < B) (hv : ∀ h k, Admits (sp := sp) u b h k L B)
    (Φ : Reference.Family v.K a.detector (fun z => fun i => g i (e₀ z)) (fun _ => U) src rows)
    (ha : ∀ᶠ z in 𝓝[base₀] 0, Reference.Generates (src z) (Φ.field z) ∧
      Spherical.Physical Q p C (src z) (Φ.field z) (y.kernel (e₀ z)) (y.exponent (e₀ z)) ∧
      Spherical.SignedLaw (Φ.field z)) :
    Columns (𝓝[base₀] 0) Q Δ v U Φ.field (y.exponent ∘ e₀) Φ.letter src rows := by
  have hz : Tendsto e₀ (𝓝[base₀] 0) (𝓝 0) :=
    ((e₀).continuous.tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ z in 𝓝[base₀] 0, (fun i => g i (e₀ z)) = 0 := self_mem_nhdsWithin
  have hh := ha.mono fun _ h => And.intro h.1 h.2.1
  have ht := y.weak_limit hi hg hz hs hh hν hS hf hQ hΔ hd hw
  obtain ⟨_,he,hk,hb,hv'⟩ := y.axis_data hi hg hz hs hh hν hS hf hm hQ hL hB hv
  exact columns_of_family (k := y.kernel ∘ e₀) Φ (ha.mono fun _ h => h.2.1)
    (ha.mono fun _ h => h.2.2) ht he hk hb hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
