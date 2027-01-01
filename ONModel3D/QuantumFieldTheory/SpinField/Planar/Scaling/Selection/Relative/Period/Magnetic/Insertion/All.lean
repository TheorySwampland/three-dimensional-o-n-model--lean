module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Vacant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The common-hole differential formula holds for all ordinary words, including the vacuum and a single magnetic leg. -/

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

theorem empty_moment {O : Family} (h : O.1 = 0) :
    specialize ψ (moment U.form O) = 1 :=
  ((U.aligned M Ψ).moment O).trans (U.empty_word M Ψ O h)

theorem odd_moment {O : Family} (ho : Interior O) (h : Odd O.1) :
    specialize ψ (moment U.form O) = 0 := by
  refine ((U.aligned M Ψ).moment O).trans ?_
  exact Short.Free.balanced a M Ψ (U.charge M) (Ψ (U.norm M)) U.spectrum U.seed
    U.prepared.available (U.prepared.lower.trans U.prepared.upper) O ho.1 h

variable {ψ u} (hu : Moves a M w ψ u)

theorem clipped_odd {O : Family} (ho : Interior O) (h : Odd O.1) {ε : ℝ} (hε : 0 < ε) :
    clipped p w U ψ u O ε = 0 := by
  funext y
  unfold clipped hard
  split
  · rename_i hh
    apply odd_density p w U ψ u (U.prepared.lower.trans U.prepared.upper) ho h
    intro i hi
    have h₁ := hh i
    rw [hi,sub_self] at h₁
    have h₂ : QFTInfra.Foundation.radius (0 : Vector) = 0 := by
      simp [QFTInfra.Foundation.radius]
    rw [h₂] at h₁
    exact (mul_pos hε (O.2 i).first_pos).not_gt h₁
  rfl

include hu in
theorem empty_density {O : Family} (h : O.1 = 0) (y : Vector) :
    density p w U ψ u O y = 0 := by
  obtain ⟨q,O⟩ := O
  change q = 0 at h
  subst q
  unfold density
  rw [Function.comp_apply,vacant_any p w U hu,map_zero]

include hu in
theorem clipped_empty {O : Family} (h : O.1 = 0) (ε : ℝ) : clipped p w U ψ u O ε = 0 := by
  funext y
  simp only [clipped,hard,empty_density p w U hu h,ite_self,Pi.zero_apply]

theorem dot_unit : Jet.dot n (1 : Jet ℂ (n+1)) = 0 := by
  have h := Jet.dot_mul (n := n) (1 : Jet ℂ (n+1)) 1
  rw [one_mul,map_one (Jet.project n),mul_one,one_mul] at h
  exact left_eq_add.mp h

include hu in
theorem hard_word (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hn : n+1 ≤ M) {O : Family} (ho : Interior O) :
    Tendsto (balanced p w U ψ u O) (𝓝[>] 0) (𝓝 (Jet.dot n (specialize ψ (moment U.form O)))) := by
  by_cases h : 2 ≤ O.1
  · exact magnetic_word p w U hd hν hS hf hQ hn hu ho h
  by_cases hz : O.1 = 0
  · rw [empty_moment U ψ hz,dot_unit]
    refine tendsto_const_nhds.congr fun ε => ?_
    rw [balanced,clipped_empty p w U hu hz,hz,zero_smul,map_zero]
    simp
  have hj : Odd O.1 := by rw [show O.1 = 1 by omega]; exact odd_one
  rw [odd_moment U ψ ho hj,map_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [balanced,clipped_odd p w U ho hj hε,odd_moment U ψ ho hj,map_zero]
  simp only [Pi.zero_apply,integral_zero]
  change (0:Jet ℂ n) = 0 - 0 * _
  rw [zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
