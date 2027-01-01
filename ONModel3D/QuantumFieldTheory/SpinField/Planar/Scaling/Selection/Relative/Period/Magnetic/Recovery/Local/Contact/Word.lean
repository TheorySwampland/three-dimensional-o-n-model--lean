module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All


/-! The finite part of a single magnetic leg uses the identical reference term as the full hard-hole formula. The one-letter word has vanishing finite part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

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
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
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

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)

variable {ψ u}
    (hu : Moves a M w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {θ : Vector → Jet ℂ n}
    (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)


open QFTInfra.Foundation (radius)
set_option maxHeartbeats 1200000

include hu hl in
theorem contact_word (hn : n+1 ≤ M) {O : Family} (ho : Interior O) (i : Fin O.1)
    {R₀ : ℝ} (hr : 0 < R₀) (hx : ∀ j, j ≠ i → R₀ < ‖locations O i - locations O j‖) :
    ∃ v, Tendsto (fun t =>
      (∫ z in annulus R₀ (t*(O.2 i).first), density p w U ψ u O (locations O i + z)) -
        halveBy (Jet.project n (specialize ψ (moment U.form O))) (pairTest p w U ψ u t))
      (𝓝[>] 0) (𝓝 v) := by
  have hd := Shrinks.radius (O.2 i).first_pos
  have he := hd.tendsto.eventually (gt_mem_nhds hr)
  by_cases hq : 2 ≤ O.1
  · obtain ⟨θ,hθ⟩ := principal p w ψ u U.prepared
    have hw := word_admissible p w U hu hl hθ ho hq
    have hg := pair_admissible p w U hu hl hθ hn (depth O i)
    let L := halveBy (Jet.project n (specialize ψ (moment U.form O)))
    have ht := contact L (i := i) hw hg (fun z => paired_constant _ _)
    obtain ⟨v,hv⟩ := enlarge hr (clear_cut hw hr hx) ht (small_cut hw i)
    refine ⟨v,hv.congr' ?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
    rw [cut_eq ht.le,← reduce_pair p w U hu hl (depth O i) ht']
    rfl
  have h₁ : O.1 = 1 := by have := i.isLt; omega
  have hodd : Odd O.1 := by rw [h₁]; exact odd_one
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hd.pos] with t ht
  have hz (z) (hz : z ∈ annulus R₀ (t*(O.2 i).first)) :
      density p w U ψ u O (locations O i + z) = 0 := by
    apply odd_density p w U ψ u (U.prepared.lower.trans U.prepared.upper) ho hodd
    intro j hj
    have hh : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
    rw [hh] at hj
    have he : z = 0 := add_left_cancel (hj.symm.trans (add_zero _).symm)
    have hu' := hz.1
    rw [he,show radius (0 : Vector) = 0 by simp [QFTInfra.Foundation.radius]] at hu'
    exact ht.not_gt hu'
  rw [setIntegral_eq_zero_of_forall_eq_zero hz,odd_moment U ψ ho hodd,map_zero]
  change (0 : Jet ℂ n) = 0 - 0 * _
  rw [zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
