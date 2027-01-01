module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Place

/-! The centered insertion is fixed by spatial signed permutations, with every color left in place. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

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

open Letter.Period.Magnetic.Short (Cloud region)
open Planar.Recovery.Letter.Restart.Symmetry (Signed point)
open Short.Spin (kernel_cube rotate_cubic turn_input)
open Smooth (turn)

local notation "Src" => source p w U.spectrum U.seed ψ u
local notation "χ" => U.charge M

variable (hc : U.seed.Cubic)
include hc

set_option maxHeartbeats 1000000 in
theorem cube_kernel (M : ℕ) (g : Signed (Fin 3)) (k : Fin q → Fin 2)
    {x : Cloud (q+1)} (hx : Function.Injective x) (j : Fin r) :
    let P := (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s)
    Smooth.kernel a M P (region x) = Smooth.kernel a M P (region (point g ∘ x)) := by
  intro P
  have hd := U.prepared.lower.trans U.prepared.upper
  have ht (i : Fin (q+1)) (l) : Short.Scaled a M 1
      (turn v r (g,1) ((P i).input l)) ((P i).input l) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · intro H
      rw [one_mul]
      exact (Smooth.turn_neutral a M (g,1) p w U.prepared.available l j).scalar H
    refine turn_input a M U.spectrum U.seed U.prepared.available hd (g,1) (k i) (k i) 1 ?_ l
    have he := rotate_cubic a M U.spectrum U.seed hd hc (g,1) (k i)
    rw [show (g,(1 : Signed (Fin 2))).2.sign (k i) = 1 from rfl,map_one] at he
    exact he
  have h := kernel_cube a M U.prepared.available (g,1) P P (fun _ => 1) ht hx
  rw [prod_const_one,one_mul] at h
  exact h

variable (ψ u)

set_option maxHeartbeats 1000000 in
theorem source_cube (g : Signed (Fin 3)) (k : Fin q → Fin 2)
    {x : Cloud q} {y : Vector} (hx : Function.Injective (Fin.cons y x : Cloud (q+1))) :
    Src (region (point g ∘ x)) k (point g y) = Src (region x) k y := by
  rw [source_read,source_read]
  have he : (Fin.cons (point g y) (point g ∘ x) : Cloud (q+1)) =
      point g ∘ (Fin.cons y x : Cloud (q+1)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  refine sum_congr rfl fun j _ => congrArg (u j * ·) (congrArg Φ ?_)
  let P := (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s)
  change Smooth.kernel a M P (region (Fin.cons (point g y) (point g ∘ x))) =
    Smooth.kernel a M P (region (Fin.cons y x))
  rw [he]
  exact (cube_kernel p w U hc M g k hx j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
