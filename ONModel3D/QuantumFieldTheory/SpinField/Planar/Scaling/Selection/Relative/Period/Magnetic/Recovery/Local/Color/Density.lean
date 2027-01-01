module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Kernel


/-! The centered energy density transforms with the polarity of its ordinary exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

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
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open Insertion
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Network.Flow.Mark.Orbit (polarity permute)
open Letter.Period.Magnetic.Short.Spin (kernel_turn turn_input rotate_signed)
open Smooth (turn)
open Letter.Period.Magnetic.Short (Scaled)
open QFTInfra.Foundation (radius)


set_option maxHeartbeats 1200000

theorem same_color (g : Signed (Fin 2)) {O : Family} (ho : Network.Flow.Plain O) :
    permute g O = Short.Free.permute g O := by
  refine congrArg (Sigma.mk O.1) (funext fun i => ?_)
  change Network.Flow.Mark.Orbit.changeItem g (O.2 i) =
    Sum.inl ((O.2 i).pin.1,(O.2 i).pin.2.1,g.perm (O.2 i).pin.2.2)
  have hh := ho i
  cases h : O.2 i with
  | inl _ => rfl
  | inr v =>
    rw [h] at hh
    exact (Nat.succ_ne_zero _ hh).elim

theorem signed_density (hd : Δ ≤ 3) (g : Signed (Fin 2)) {O : Family} (ho : Network.Flow.Mark.Exterior O) :
    polarity g O • density p w U ψ u (permute g O) 0 = density p w U ψ u O 0 := by
  have hx : Function.Injective (Fin.cons (0:Vector) (locations O) : Cloud (O.1+1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => ho.2.2 i hi,ho.2.1⟩
  have hs := signed_source p w U ψ u hd g (colorAt O) hx
  have hp : polarity g O = ∏ i, g.sign (colorAt O i) := by
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (ho.1 i)
  have hf : Short.Cubic.factor M U (Short.Free.permute g O) = Short.Cubic.factor M U O := by
    rw [Short.Cubic.factor,Short.Cubic.factor,Short.Free.same_unit]
    rfl
  rw [hp,same_color g ho.1]
  simp only [density,Function.comp_apply,Short.Free.same_position,hf,hs,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
