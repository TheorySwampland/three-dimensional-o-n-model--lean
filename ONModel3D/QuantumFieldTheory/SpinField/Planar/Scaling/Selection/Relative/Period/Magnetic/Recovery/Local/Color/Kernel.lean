module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Family


/-! The inserted neutral slot remains fixed under every signed color permutation. The magnetic slots supply the polarity of the exterior. -/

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


set_option maxHeartbeats 1000000

theorem signed_kernel (hd : Δ ≤ 3) (g : Signed (Fin 2)) (k : Fin q → Fin 2)
    {x : Cloud (q+1)} (hx : Function.Injective x) (j : Fin r) :
    Smooth.kernel a M (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s)
      (Short.region x) = (∏ i, g.sign (k i)) • Smooth.kernel a M
        (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ g.perm ∘ k) : Fin (q+1) → Label s)
        (Short.region x) := by
  let P : Fin (q+1) → Label s := Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k)
  let T : Fin (q+1) → Label s :=
    Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ g.perm ∘ k)
  let t : Fin (q+1) → B := Fin.cons 1 (fun i => algebraMap ℝ B (g.sign (k i)))
  have ht (i) (l) : Scaled a M (t i) (turn v r (1,g) ((P i).input l)) ((T i).input l) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · intro H
      change _ = 1 * _
      rw [one_mul]
      exact (Smooth.turn_neutral a M (1,g) p w U.prepared.available l j).scalar H
    exact turn_input a M U.spectrum U.seed U.prepared.available hd (1,g) (k i) _ _
      (rotate_signed a M U.spectrum U.seed hd g _) l
  have h := kernel_turn a M U.prepared.available (1,g) rfl P T t ht hx
  have hm : (∏ i, t i) = algebraMap ℝ B (∏ i, g.sign (k i)) := by
    simp only [t,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul,map_prod]
  rw [hm,← Algebra.smul_def] at h
  exact h

theorem signed_source (hd : Δ ≤ 3) (g : Signed (Fin 2)) (k : Fin q → Fin 2)
    {x : Cloud q} {y : Vector} (hx : Function.Injective (Fin.cons y x : Cloud (q+1))) :
    source p w U.spectrum U.seed ψ u (Short.region x) k y = (∏ i, g.sign (k i)) •
      source p w U.spectrum U.seed ψ u (Short.region x) (g.perm ∘ k) y := by
  rw [source_read,source_read,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change u j * Φ (Smooth.kernel a M (Fin.cons (Smooth.neutral p w j)
    (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s) (Short.region (Fin.cons y x))) = _
  rw [signed_kernel p w U hd g k hx,map_smul,mul_smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
