module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Listen
import Mathlib.Tactic.Linarith

/-! Each scalar observation of the normalized shell series is summable. The subtraction uses the same annular coefficient at every point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open MeasureTheory
open QFTInfra.Foundation (radius)
local notation "Ψ" => Pair.jetRead a M ψ


local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable {ψ u} (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {O : Family} (ho : Interior O)

open Network.Flow.Joint.Density.Annulus (Total total total_spec)

variable {d₀ R₁ : ℝ} (hd : 1 < d₀) (hR : 0 < R₁)

include hθ hd in
theorem principal_total :
    Total (band 0 d₀⁻¹ 1) θ (total (band 0 d₀⁻¹ 1) θ) := by
  refine total_spec fun μ => band_integrable fun z hz _ => ?_
  have h₀ : z ≠ 0 := by
    have hh := (inv_pos.mpr (one_pos.trans hd)).trans_le hz
    intro he
    simp [he,QFTInfra.Foundation.radius] at hh
  exact μ.continuous_of_finiteDimensional.continuousAt.comp
    ((principal_continuous p w U hθ).continuousAt (isOpen_ne.mem_nhds h₀))

include ho hu hθ hl

set_option maxHeartbeats 1200000 in
theorem whole_far {a₀ : ℕ → ℝ} (ha : Monotone a₀) {x : Vector}
    (hc : ∀ i, radius (locations O i-x) < a₀ 0) (μ : Dual ℝ J) :
    Summable fun j => μ (total (band x (a₀ j) (a₀ (j+1))) (I₀ O)) := by
  have hi : IntegrableOn (fun z => μ (I₀ O z)) {y | a₀ 0 ≤ radius (y-x)} :=
    μ.toContinuousLinearMap.integrable_comp (whole_exterior p w U hu hθ hl ho hc)
  refine (exterior_summable ha hi).congr fun j => ?_
  symm
  exact (density_total p w U ψ u ho (fun y h₁ _ i hi =>
    (not_lt.mpr h₁) ((hi ▸ hc i : radius (y-x) < a₀ 0).trans_le (ha (Nat.zero_le j)))) μ).2

include hd hR in
set_option maxHeartbeats 1800000 in
theorem whole_near (i : Fin O.1)
    (hc : ∀ j, i ≠ j → R₁ < radius (locations O j - locations O i))
    (μ : Dual ℝ J) :
    Summable fun j =>
      μ (total (band (locations O i) (shrinking R₁ d₀ (j+1)) (shrinking R₁ d₀ j)) (I₀ O) -
        total (band 0 d₀⁻¹ 1) θ * Z₀ O) := by
  let L := μ.comp (LinearMap.mulRight ℝ (Z₀ O))
  have hh (z : Vector) (hz : z ≠ 0) (hr : radius z ≤ R₁) :
      ∀ j, locations O j ≠ locations O i + z := by
    intro j he
    by_cases h : i = j
    · subst j
      exact hz (add_left_cancel (he.symm.trans (add_zero _).symm))
    have ht := hc _ h
    rw [he,add_sub_cancel_left] at ht
    exact (not_lt.mpr hr) ht
  have ht := principal_total p w U hθ hd L
  have hf (z : Vector) (hz : z ≠ 0) (hr : radius z ≤ R₁) :=
    density_continuous p w U ψ u ho μ (hh z hz hr)
  have hg : ContinuousOn (fun z => L (θ z)) {z | z ≠ 0} :=
    L.continuous_of_finiteDimensional.comp_continuousOn (principal_continuous p w U hθ)
  have hs (c : ℝ) (hc : 0 < c) (z) (hz : z ≠ 0) : c^3 • L (θ (c • z)) = L (θ z) := by
    rw [← map_smul,principal_homogeneous p w U hθ hu hl c hc z hz]

  obtain ⟨δ,hδ,hf₀⟩ := whole_contact p w U hu hθ hl ho i
  have hm : IntegrableOn (fun z => μ (I₀ O (locations O i + z)) - L (θ z)) (puncture δ) := by
    have hm := μ.toContinuousLinearMap.integrable_comp hf₀
    refine IntegrableOn.congr_fun hm (fun z _ => ?_) (puncture_measurable _)
    exact map_sub μ _ _
  refine (contact_summable hd hR (f := fun z => μ (I₀ O z)) hf hg hs
    ⟨δ,hδ,hm⟩).congr fun j => ?_
  have hi : shrinking R₁ d₀ j ≤ R₁ := by
    simpa only [shrinking,pow_zero,inv_one,mul_one] using shrinking_anti hR hd (Nat.zero_le j)
  rw [map_sub,← ht.2]
  refine congrArg (· - L (total (band 0 d₀⁻¹ 1) θ)) ?_
  symm
  refine (density_total p w U ψ u ho (fun y hl hr => ?_) μ).2
  have he : y-locations O i ≠ 0 := by
    intro h₀
    have hz := (shrinking_pos hR hd (j+1)).trans_le hl
    rw [h₀] at hz
    simp [QFTInfra.Foundation.radius] at hz
  simpa only [add_sub_cancel] using hh _ he (hr.trans hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
