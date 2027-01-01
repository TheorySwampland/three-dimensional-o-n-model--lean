module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach

/-! Apply the vanishing discrepancy to the actual normalized magnetic insertion, simultaneously at all legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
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


open UniqueCFT UniqueCFT.Rigidity
open Smooth (positions)
open Ward (flow flow_fixed dilation_scale)
open Letter.Period.Magnetic.Short.Free (Fields)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

local notation "W" => labels p w (label U.spectrum U.seed)
local notation "φ" => Selection.Return.Local.Response.lower a M ψ
local notation "Φ" => Pair.jetRead a M φ

open Letter.Period.Magnetic.Short (locations)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open MeasureTheory
local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
    {O : Family} (ho : Network.Flow.Mark.Interior O)

include ho in
theorem density_measurable (μ : Dual ℝ J) : Measurable (fun y => μ (I₀ O y)) := by
  let A := Set.range (locations O)
  have ha : A.Finite := Set.finite_range _
  have hc : ContinuousOn (fun y => μ (I₀ O y)) Aᶜ := by
    intro y hy
    exact (density_continuous p w U ψ u ho μ (fun i hi => hy ⟨i,hi⟩)).continuousWithinAt
  let _ : Countable A := ha.countable.to_subtype
  exact measurable_of_restrict_of_restrict_compl ha.measurableSet
    (measurable_of_countable _) hc.domRestrict.measurable

include ho hu hθ hl

theorem leg_negligible (μ : Dual ℝ J) (i : Fin O.1) :
    Negligible (locations O i) (fun y => μ (I₀ O y)) := by
  let L := μ.comp (LinearMap.mulRight ℝ (Z₀ O))
  refine contact _ (g := fun z => L (θ z)) (fun z hz => ?_) (fun c hc z hz => ?_) ?_
  · exact L.continuous_of_finiteDimensional.continuousAt.comp
      ((principal_continuous p w U hθ).continuousAt (isOpen_ne.mem_nhds hz))
  · rw [← smul_eq_mul,← map_smul,principal_homogeneous p w U hθ hu hl c hc z hz]
  obtain ⟨δ,hδ,hf⟩ := whole_contact p w U hu hθ hl ho i
  refine ⟨δ,hδ,IntegrableOn.congr_fun (μ.toContinuousLinearMap.integrable_comp hf)
    (fun z _ => ?_) (puncture_measurable _)⟩
  exact map_sub μ _ _

variable {κ : Type} (F : Network.Flow.Frame κ) (N : Network.Flow.Tuning κ)

theorem density_difference :
    Weak.Approach Set.univ (fun j y =>
      hard (locations O) (fun i => (O.2 i).first) (Clip.width F N j) (I₀ O) y -
      clipped p w U ψ u O (Clip.width F N j) y) 0 := by
  intro μ
  have hs := hard_small (locations O) (fun i => (O.2 i).first)
    (fun i => (O.2 i).first_pos) (leg_negligible p w U hu hθ hl ho μ)
    (density_measurable p w U (ψ := ψ) (u := u) ho μ)
  have hi := (Clip.width_limit F N).eventually hs.1
  have ht := hs.2.comp (Clip.width_limit F N)
  simp only [clipped,hard,Selection.Letter.Period.Magnetic.Insertion.hard,map_sub,apply_ite μ,
    map_zero,integrableOn_univ,setIntegral_univ,Function.comp_def] at *
  exact ⟨hi,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
