module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Place
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The weighted velocity is fixed by the neutral transfer. The one-point function of the corresponding insertion vanishes by dilation about its own position. -/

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

variable {u ψ} (hu : Moves a M w ψ u)

include hu in
theorem static :
    T₀ *ᵥ (E₀ *ᵥ u) = E₀ *ᵥ u := by
  have ht : Short.Cubic.motion M Φ w *ᵥ u = u := by
    have hm : Short.Cubic.motion M Φ w =
        (Φ).toRingHom.mapMatrix ((a.eval M).toRingHom.mapMatrix (1+w.increment)) := by
      rw [map_add,map_one,map_add,map_one]
      rfl
    rw [hm]
    have hv := funext (velocity_block hu)
    exact hv
  rw [Matrix.mulVec_mulVec,Short.Cubic.motion_law,← Matrix.mulVec_mulVec,ht]

set_option maxHeartbeats 700000 in
theorem advance_entry (i : I₃) (j : Fin r) :
    Φ (U.spectrum.entry a M i ((Smooth.neutral p w j).advance.input 0)) =
      b^(-(3:ℝ)) • (T₀ * E₀) i j := by
  let W := Smooth.neutral p w j
  have hm : Selection.Return.Local.posterior s (W.input 0) = W.advance.input 0 := by
    rw [← W.advance_input 0]
    exact W.advance.frame.normalized_step 0 _
  rw [← hm,U.spectrum.motion,map_smul]
  have ht : T₀ = 1 + Matrix.of (fun i k => Φ (a.eval M ((U.spectrum.layer 3).increment i k))) := by
    change (Φ).toRingHom.mapMatrix (Short.Cubic.step a M U.spectrum 3) = _
    rw [Short.Cubic.step,map_add,map_one]
    rfl
  rw [ht,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
  have he (k : I₃) : U.spectrum.entry a M k (W.input 0) = U.spectrum.entry a M k (w.centered j) :=
    Smooth.neutral_entry a M p w U.prepared.available U.spectrum k j
  simp only [he,map_add,map_sum,map_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
