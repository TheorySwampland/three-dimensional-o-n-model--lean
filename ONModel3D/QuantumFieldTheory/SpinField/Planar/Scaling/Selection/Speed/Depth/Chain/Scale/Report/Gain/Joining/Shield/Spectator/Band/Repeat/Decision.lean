module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Repeat.Installed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Probe
import Mathlib.Tactic.NormNum

/-! Use the later design to choose the private support and retain
the original seam rank and both prices on all repeated directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Repeat

open Paired (Column Tariff)
open scoped Paired
open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (Mass scale)
open Letter.Period.Magnetic.Report (Step)
open Meet.Terminal (rule)
open Precision.Seed.Bare.Rooted (Prepared Priced)
open UniqueCFT.Report (Law)
open Acceleration
open Chain.Scale.Report.Gain

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small

open Experiment (Direction)
open Shield.Frontier.Letter.Activation.Route

variable {j₁ : Repeat x k₀}
    {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : j₁.next.Session} {t : s.Record} {z : t.Sheet} {v : Motion j₁ a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes j₁.v} (d : Insertion j₁ u v π)

local notation "dc" => j₁.design.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes j₁.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "curve" => a.B.J.move ∘ v.f ∘ Γ
local notation "letters" => fun i : V₁ => fun τ : ℝ =>
  c.U (a.B.X.F.widen a.R.μ.val a.R.θ.val (curve (τ • i.val)))

open scoped NNReal
open Translation.Reversal.Monomial (probe_room inside_le)

local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "N₀" => a.strongTuning
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u j₁.v.a) a.R.δ)
local notation "v₁" => r₂*Precision.Chart.Child.inside m₀ a.B.u
local notation "v₂" => r₂*Precision.Chart.Child.inside m₀ (max a.B.u j₁.v.a)
local notation "mounted₀" => fun i => Band.mounted a.R.ℓ c.S.grading a.B.X.h.upper
  a.B.X.h.fit.one a.R.θ (letters i)

include d

theorem Insertion.private_bounds :
    r₂/2 ≤ u₁ ∧ 0 ≤ v₁ ∧ u₁+v₁ < r₂ ∧
    a.B.X.F.protect*d.B₂ ≤ Cell.margin r₂ u₁ v₁ := by
  obtain ⟨_,_,_,hu,_,_,_⟩ := Live.radii m₀ a.R.length j₁.v.actual.narrow
  have h₀ : 0 ≤ a.B.u := (by norm_num : (0:ℝ) ≤ 1/3).trans a.B.X.h.lower
  have hr := (scale a.B.X.F a.R.ℓ).property.le
  have hv : v₁ ≤ v₂ :=
    mul_le_mul_of_nonneg_left (inside_le (le_max_left ..)) hr
  exact ⟨hu.le,mul_nonneg hr (Precision.Chart.Child.inside_nonneg _ h₀),
    probe_room (X := a.B.X) (m := m₀) (ℓ := a.R.ℓ) d.narrow,
    d.size.trans (div_le_div_of_nonneg_right (sub_le_sub_left hv _) (by norm_num))⟩

set_option maxHeartbeats 3600000 in
theorem Insertion.decision {θ : Wide} (hw : a.R.μ.val < θ.val) (hχ : θ.val < a.R.θ.val) :
    let _ := a.B.t.nonempty
    ∃ P ≥ (1:ℝ), ∃ Q₁ ≥ (1:ℝ),
      1 ≤ Band.rate a.B.X.F N₀ d.B₂ r₂ u₁ v₁ x.s.rank d.C₁ d.M₁ θ a.R.θ P Q₁ ∧
      ∃ gU : ∀ (i : V₁) (p : Word Λ m₀) (j : Site), Band.Motion P Q₁ (mounted₀ i p j),
        ∀ (i : V₁) (V : Finset Site), ∃ ρ > (0:ℝ≥0), ∀ (p : Word Λ m₀) (j : ↥V),
          (Band.stepGerm (d.privateSeam i) d.room d.privateSetup d.privateSize hw hχ
            d.private_bounds.1 d.private_bounds.2.1 d.private_bounds.2.2.1 (gU i p j.val)).Room ρ := by
  let _ := a.B.t.nonempty
  obtain ⟨P,hP,Q₁,hQ,hU⟩ := d.mounted_motion
  let gU := fun i p j => Classical.choice (hU i p j)
  obtain ⟨i₀⟩ := d.nonempty
  refine ⟨P,hP,Q₁,hQ,Band.rate_one (d.privateSeam i₀) d.room d.privateSetup
    d.privateSize hw hχ v₁ hP hQ,gU,fun i V => ?_⟩
  obtain ⟨ρ,hρ,hr⟩ := Band.Germ.together (fun y : Word Λ m₀ × ↥V =>
    Band.stepGerm (d.privateSeam i) d.room d.privateSetup d.privateSize hw hχ
      d.private_bounds.1 d.private_bounds.2.1 d.private_bounds.2.2.1 (gU i y.1 y.2.val))
  exact ⟨ρ,hρ,fun p j => hr (p,j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Repeat
end
