module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Realize

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Changing both units on a fixed pair shifts the relative hard cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift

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

open Letter.Period.Magnetic.Short (region Cloud locations units tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open Critical (Spacing)
open Letter.Period.Magnetic.Germ (specialize)
open Smooth (kernel)
open MeasureTheory

open Network.Flow.Frame (couple)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a (M+1) w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a (M+1) ψ))
    (d : Spacing)

local notation "Φ" => Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "χ" => U.charge (M+1)
local notation "O" => couple d d

theorem unit_locations : locations (couple d d) = unitPair := by
  funext i
  fin_cases i <;> rfl

theorem couple_interior : Interior (couple d d) := by
  refine ⟨Network.Flow.Frame.couple_plain d d,?_⟩
  change Function.Injective (locations (couple d d))
  rw [unit_locations]
  exact unitPair_injective

theorem factor_pair : Φ (χ d.val⁻¹)^2 * Φ (Short.Cubic.factor (M+1) U O) =
    Φ (U.norm (M+1))^2 := by
  have h : units χ O = χ d.val ^ 2 := by
    change (∏ i : Fin 2, χ (((couple d d).2 i).first)) = _
    rw [Fin.prod_univ_two,pow_two]
    rfl
  rw [Short.Cubic.factor,h,map_mul,map_pow,map_pow,mul_left_comm,← mul_pow,← map_mul,
    U.charge_inv (M+1) _ d.property,map_one,one_pow,mul_one]
  rfl

include hu hl in
set_option maxHeartbeats 1600000 in
theorem clipped_pair :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Φ (χ d.val⁻¹)^2 * (∫ z, clipped p w U ψ u O t z) =
      pairTest p w U ψ u (t*d.val) := by
  filter_upwards [Recovery.Local.Word.integrable p w U hu hl (couple_interior d)] with t ht
  let L := times (Φ (χ d.val⁻¹)^2)
  change L _ = _
  rw [← L.integral_comp_comm ht,pairTest]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he (i : Fin 2) : ((couple d d).2 i).first = d.val := by
    fin_cases i <;> rfl
  have hk : colorAt O = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  change L (hard (ι := Fin 2) (locations O) (fun i => ((couple d d).2 i).first)
    t (density p w U ψ u O) z) = _
  simp only [hard,he,unit_locations,density,hk,Function.comp_apply,mul_one]
  by_cases hh : ∀ i : Fin 2, t*d.val < QFTInfra.Foundation.radius (z-unitPair i)
  · rw [ite_eq_left hh,ite_eq_left hh]
    change Φ (χ d.val⁻¹)^2 * (Φ (Short.Cubic.factor (M+1) U O) * _) = _
    rw [← mul_assoc,factor_pair]
    rfl
  rw [ite_eq_right hh,ite_eq_right hh]
  exact map_zero L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift
end
