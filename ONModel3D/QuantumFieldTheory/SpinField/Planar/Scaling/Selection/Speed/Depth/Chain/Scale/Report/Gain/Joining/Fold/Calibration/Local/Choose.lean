module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Early
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The canonical finite budget uses only the original trial, its channel and its assembled visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Joining
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    (x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

open Meet.Restart.Tagged (reader)
open Recovery.Letter.Restart.Symmetry (bits)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Joining.History (Matches Stage Disclosure)
open Chain.Scale.Report.Gain.Joining.Passage.Cover (Canonical)
open Radial.Magnetic.Word.Restore.Product (Paid)
open UniqueCFT.Report (Law)
open Experiment (Visits Funding)
open Shield.Frontier.Letter
open Reference

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "Δ₀" => dimension p Q
local notation "Δ₁" => ((width m₀:ℝ)^Δ₀)
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ Δ₁ x.t x.D 1
local notation "V₀" => reader x.h x.ψ x.ξ

open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope_budget)

open Chain.Scale.Report.Gain

set_option maxHeartbeats 3600000 in
theorem firstBudget {χ c α : ℝ} (hχ : χ ∈ Set.Ioc (0:ℝ) 1)
    (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (H fee C₀ : ℝ) (K₀ : ℕ) (θ : Wide)
    (v μ₁ gap S₀ : ℝ) :
    Nonempty {B : x.FirstBudget H χ c fee C₀ α K₀ θ // B.Reserved v μ₁ gap S₀} := by
  have hm : 0 < m₀ := by
    have hw₀ := x.v.wide
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at hw₀
    norm_num [width] at hw₀
  obtain ⟨κ₀,hκ,hκ',hvs⟩ := x.assembled.visits 1
  obtain ⟨vis⟩ := hvs hκ le_rfl
  rw [x.witness.action] at vis
  have hs := Carrier.Contact.zero_field hν hS hp hw
    (Network.Eliminate.Origin.Cap.Traction.sealed hν hS hp hw) m₀ 1 hm
  obtain ⟨U,_,_,_,_,J,b,G,u⟩ := Balance.tracked x.route
  obtain ⟨s,hmt,hd,hca,_⟩ := Experiment.canonical ν x.v.U.letter u x.assembled.kernel
  obtain ⟨P⟩ := (Seed.Single.pair hν).choose_spec.2 x.errors.reserve m₀ s.length hm hχ hc
  obtain ⟨f,hm₁,hl,_,hC,_⟩ := Experiment.funding (l := Translation.Packet.capacity H)
    hν hs le_rfl hκ hκ' u P hd hca x.v.interior (2*max (Seed.Cap.Square.price K₀ m₀) C₀ + 12)
    fee (le_refl (1025:ℕ)) one_pos zero_le_one (show 0 ≤ (4:ℝ) by norm_num)
  obtain ⟨K,hK,hH,hw₁,b₁,hb₁,hS₀,hfloor,d,htax,hd₁,hd₂,hd₃,hd₄,g,hg,hk⟩ :=
    Experiment.recorded_fees m₀ H v μ₁ gap S₀ f.floor
  obtain ⟨k₁,hk₁,hk₂⟩ := hk.exists
  have hwide : 4*Real.log (width m₀) ≤ (k₁:ℝ) := by
    have hlog := Real.log_nonneg (show 1 ≤ (width m₀:ℝ) by
      exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m₀)
    linarith only [hlog,hk₂]
  obtain ⟨T₁,hT,_,_,ρ,hρ,hsmall,C₁,hC₁,γ,hγ,_,η₂,hη₂,hfinite⟩ :=
    f.earlyAt hS hp hQ x.v.system k₁ hα hα'
  refine ⟨⟨⟨U,J,b,G,u,s,hmt,hd,hca,P,κ₀,vis,f,hm₁,hl,hC,k₁,hwide,T₁,η₂,ρ,C₁,γ,hT,
    hη₂,hρ,hsmall,hfinite,?_⟩,
    K,hK,hH,hw₁,b₁,hb₁,hS₀,hfloor,d,htax,hd₁,hd₂,hd₃,hd₄,g,hg,hk₁,hk₂⟩⟩
  intro d
  exact Physical.Stationary.both P.menu d k₁
    (show 0 ≤ Activation.Record.ceiling θ from mul_nonneg (by norm_num) (Real.exp_pos _).le) hC₁ hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
