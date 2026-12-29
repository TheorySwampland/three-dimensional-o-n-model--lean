module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Each label carries one energy, a frame at any finite cutoff and
a vector of formal coefficients. Normalization uses the inverse of
the full transfer on this frame, before reducing modulo the stationary
relations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Product (joint defect)
open Filter
open scoped Topology

variable {q : ℕ}

structure Label (s : Setup v r) where
  cutoff : ℝ
  energy : ℝ
  frame : Frame s cutoff energy
  vector : Band.EnergyIndex v cutoff energy → MvPowerSeries (Fin r) ℝ

def Label.input (w : Label s) (n : ℕ) : Test :=
  w.frame.normalized n w.vector

def batch (P : Fin q → Label s) (n : ℕ) (i : Fin q) := (P i).input n

def totalEnergy (P : Fin q → Label s) := ∑ i, (P i).energy

def gridRead (L : Dual ℝ B) (P : Fin q → Label s) (n : ℕ) (z : Mesh q) :=
  L (joint a M (batch P n) (sites z))

theorem batch_step (P : Fin q → Label s) (n : ℕ) :
    (fun i => posterior s (batch P (n+1) i)) = batch P n :=
  funext fun i => (P i).frame.normalized_step n _

theorem batch_above {T : ℝ} (V : Spectrum s T) (P : Fin q → Label s)
    (n : ℕ) (i : Fin q) : V.Above a M (P i).energy (batch P n i) :=
  (P i).frame.normalized_above V a M n _

theorem batch_amount (P : Fin q → Label s) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ n,
      ∏ i, amount v M k p (batch P n i) ≤ C * pathRate m (-totalEnergy P) N n := by
  choose N D hD h using fun i => (P i).frame.normalized_amount M k p hp (P i).vector
  refine ⟨∑ i, N i,∏ i, D i,prod_nonneg fun i _ => hD i,fun n => ?_⟩
  refine (prod_le_prod₀ (fun _ _ => amount_nonneg ..) (fun i _ => h i n)).trans_eq ?_
  rw [prod_mul_distrib,Band.Path.pathRate_prod,Finset.sum_neg_distrib]
  rfl
theorem grid_step (L : Dual ℝ B) (P : Fin q → Label s) (n : ℕ) (z : Mesh q) :
    gridRead a M L P (n+1) (width m • z) - gridRead a M L P n z =
      L (defect a M (batch P (n+1)) (sites z)) := by
  let J := Product.indices q
  let Y := Product.groupedSeries s J (batch P (n+1)) (fun i => width m • sites z i)
  have h : gridRead a M L P (n+1) (width m • z) =
      L (a.eval M (reading s.dynamics.Q (posterior s Y))) := by
    rw [gridRead,sites_scale]
    exact congrArg L (Letter.Period.packet_stationary_read s a M Y)
  rw [h,defect,Product.stepError,batch_step,map_sub,map_sub,map_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
