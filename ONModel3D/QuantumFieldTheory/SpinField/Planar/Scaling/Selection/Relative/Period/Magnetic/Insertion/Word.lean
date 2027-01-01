module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Every separated word with at least two legs satisfies the same hard-hole differential identity, with the common unit-distance subtraction. -/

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

open Letter.Period.Magnetic.Short (region locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open Letter.Period.Magnetic.Germ (specialize)
open MeasureTheory
variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

def balanced (O : Family) (ε : ℝ) :=
  (∫ y, clipped p w U ψ u O ε y) -
    halveBy (Jet.project n (specialize ψ (moment U.form O))) (O.1 • pairTest p w U ψ u ε)

variable {ψ u}

set_option maxHeartbeats 900000 in
theorem converted (hu : Moves a M w ψ u) (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {O : Family} (ho : Interior O)
    (h : Result p w U ψ u (region (locations O)) (colorAt O) (depth O)) :
    Tendsto (balanced p w U ψ u O) (𝓝[>] 0) (𝓝 (Jet.dot n (specialize ψ (moment U.form O)))) := by
  rw [moment_eq U ψ ho]
  unfold Result at h
  dsimp only at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : ∏ i, Jet.project n (unit U ψ (depth O i)) =
      Pair.jetRead a M (lower a M ψ) (Short.Cubic.factor M U O) := by
    rw [← map_prod,factor_eq]
    rfl
  rw [spherical,balanced,moment_eq U ψ ho,map_mul,map_prod]
  simp only [Function.comp_apply,reduce_pair p w U hu hl _ hε,sum_const,card_univ,Fintype.card_fin]
  rw [hp]
  rfl

theorem magnetic_word (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hn : n+1 ≤ M) (hu : Moves a M w ψ u)
    {O : Family} (ho : Interior O) (hq : 2 ≤ O.1) :
    Tendsto (balanced p w U ψ u O) (𝓝[>] 0) (𝓝 (Jet.dot n (specialize ψ (moment U.form O)))) := by
  have hl := arc_laws U.prepared p w U.positive.le hd hν hS hf hQ n (by omega) (lower a M ψ)
  refine converted p w U hu hl ho ?_
  obtain ⟨q,O⟩ := O
  change 2 ≤ q at hq
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact result p w U hd hν hS hf hQ hn hu ho.2 _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
