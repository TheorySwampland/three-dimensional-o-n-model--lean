module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Move


/-! The stationary density has cubic covariance about every point away from the ordinary legs, including the empty observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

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
open QFTInfra.Foundation (radius)



open Network.Flow (Plain Sphere)
open Placement (place)
open Short.Free (placed)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable {ψ u} (hu : Moves a M w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {O : Family}

def centered (x : Vector) (O : Family) := place (-x) ⟨1,one_pos⟩ O

theorem centered_positions (x : Vector) (O : Family) (i : Fin O.1) :
    locations (centered x O) i = locations O i - x := by
  change (Initial.Place.act (-x,⟨1,one_pos⟩) (O.2 i)).center = _
  rw [Initial.Place.center]
  change (1:ℝ) • (O.2 i).center + -x = _
  rw [one_smul]
  rfl

theorem centered_exterior (ho : Interior O) {x : Vector} (hx : ∀ i, locations O i ≠ x) :
    Network.Flow.Mark.Exterior (centered x O) := by
  have hp : Plain (centered x O) := by
    unfold centered
    have he := Seed.plain_placed ho.1 (-x,⟨1,one_pos⟩)
    dsimp only at he
    rw [← he]
    exact fun _ => rfl
  refine ⟨hp,fun i j hij => ?_,fun i => ?_⟩
  · change locations (centered x O) i = locations (centered x O) j at hij
    rw [centered_positions x O i,centered_positions x O j] at hij
    exact ho.2 (sub_left_inj.mp hij)
  exact (centered_positions x O i).trans_ne (sub_ne_zero.mpr (hx i))

theorem identity (O : Family) : place 0 ⟨1,one_pos⟩ O = O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Placement.shift 0 ((O.2 i).scale ⟨1,one_pos⟩) = _
  cases O.2 i <;> simp [Placement.shift,Network.Flow.Item.scale]

include hu hl

theorem transport (ho : Interior O) {x : Vector} (hx : ∀ i, locations O i ≠ x)
    (c : Vector) (d : Spacing) :
    d.val^3 • density p w U ψ u (place c d O) (c + d.val • x) =
      density p w U ψ u (centered x O) 0 := by
  have he := centered_exterior ho hx
  by_cases hz : O.1 = 0
  · rw [empty_density p w U hu (O := place c d O) hz,
      empty_density p w U hu (O := centered x O) hz,smul_zero]
  have ht := source_placed p w U hu hl (c + d.val • x,d) he (Nat.pos_of_ne_zero hz)
  rw [Seed.plain_placed he.1] at ht
  change d.val^3 • density p w U ψ u (place (c + d.val • x) d (centered x O)) _ = _ at ht
  rw [centered,Local.Point.place_twice (z := c) (c := d) (by rw [smul_neg,add_neg_cancel_right])
    (mul_one _).symm] at ht
  exact ht

theorem affine (ho : Interior O) {x : Vector} (hx : ∀ i, locations O i ≠ x)
    (c : Vector) (d : Spacing) :
    d.val^3 • density p w U ψ u (place c d O) (c + d.val • x) =
      density p w U ψ u O x := by
  have hh := transport p w U hu hl ho hx 0 ⟨1,one_pos⟩
  simp only [identity,one_pow,one_smul,zero_add] at hh
  exact (transport p w U hu hl ho hx c d).trans hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
