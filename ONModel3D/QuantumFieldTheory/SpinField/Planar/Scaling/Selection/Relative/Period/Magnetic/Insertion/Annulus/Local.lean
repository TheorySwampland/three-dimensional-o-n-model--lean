module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Physical
import Mathlib.Tactic.Linarith

/-! Lift admissibility to the normalized word and its contact and exterior regions. -/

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

include hu hθ hl ho in
theorem whole_admissible (hq : 2 ≤ O.1) :
    Admissible (locations O) (fun i => (O.2 i).first) (I₀ O) (fun z => θ z * Z₀ O) := by
  have ht := Recovery.Local.Contact.word_admissible p w U hu hl hθ ho hq
  have he : Jet.project n (specialize ψ (moment U.form O)) = Z₀ O := by
    exact (U.aligned M Φ).moment O
  rw [he] at ht
  exact ht

include hu hθ hl ho in
theorem whole_exterior {o : Vector} {R₁ : ℝ} (hO : ∀ i, radius (locations O i-o) < R₁) :
    IntegrableOn (I₀ O) {y | R₁ ≤ radius (y-o)} := by
  by_cases hq : 2 ≤ O.1
  · exact outside_integrable hO (whole_admissible p w U hu hθ hl ho hq)
  have hm : MeasurableSet {y | R₁ ≤ radius (y-o)} := measurableSet_le measurable_const
    (Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)).measurable
  refine (integrable_zero Vector J volume).integrableOn.congr_fun (fun y hy => ?_) hm
  by_cases hz : O.1 = 0
  · exact (empty_density p w U hu hz y).symm
  have he : Odd O.1 := by rw [show O.1 = 1 by omega]; exact odd_one
  exact (odd_density p w U ψ u (U.prepared.lower.trans U.prepared.upper) ho he y
    fun i hi => (not_lt.mpr hy) (hi ▸ hO i)).symm

include hu hθ hl ho in
theorem whole_contact (i : Fin O.1) :
    ∃ δ > 0, IntegrableOn (fun z => I₀ O (locations O i + z) - θ z * Z₀ O)
      (puncture δ) := by
  by_cases hq : 2 ≤ O.1
  · exact (whole_admissible p w U hu hθ hl ho hq).principal i
  have h₀ := Fin.pos i
  have he : O.1 = 1 := by omega
  have hj : Odd O.1 := by rw [he]; exact odd_one
  have hm : Z₀ O = 0 := Short.Free.balanced a M Φ (U.charge M) (Φ (U.norm M))
    U.spectrum U.seed U.prepared.available (U.prepared.lower.trans U.prepared.upper) O ho.1 hj
  refine ⟨1,one_pos,(integrable_zero Vector J volume).integrableOn.congr_fun
    (fun z hz => ?_) (puncture_measurable _)⟩
  have hne (j : Fin O.1) : locations O j ≠ locations O i + z := by
    have hi : j = i := Fin.ext (by omega)
    rw [hi]
    exact fun h => (norm_pos_iff.mp hz.1) (add_left_cancel (h.symm.trans (add_zero _).symm))
  rw [odd_density p w U ψ u (U.prepared.lower.trans U.prepared.upper) ho hj _ hne,
    hm,mul_zero,sub_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
