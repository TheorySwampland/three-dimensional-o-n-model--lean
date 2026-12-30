module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Insert a whole short cluster into the first slot of the outer
configuration. The low part is a finite sum of ordinary label
readings. The complementary term is the high cluster estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {p q : ℕ} {T : ℝ}

private theorem indices_append (p q : ℕ) :
    indices (q+p) = (indices q).map (Fin.castAdd p) ++ (indices p).map (Fin.natAdd q) := by
  rw [indices,List.ofFn_add,indices,indices,List.map_ofFn,List.map_ofFn]
  rfl

theorem joint_group (f : Fin q → Test) (g : Fin p → Test) (w : Fin q → Site) (y : Fin p → Site) :
    joint a M (Fin.append f g) (Fin.append w y) =
      joint a M (Fin.cons (groupedSeries s (indices q) f w) g : Fin (p+1) → Test) (Fin.cons 0 y) := by
  rw [joint,joint,Product.observation,Product.observation,indices_append,Product.grouped_append,
    Product.grouped_map,Product.grouped_map,Smooth.indices_succ,Product.groupedSeries_cons,
    Product.grouped_map]
  have h₀ (x : Test) : linear (S 0) x = x := by
    rw [Meet.Restart.Layer.shiftMap_zero]
    exact Series.ext fun _ => rfl
  simp only [Function.comp_def,Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.cons_succ,h₀]

variable (V : Spectrum s T) (P : Fin q → Label s) (O : Fin p → Label s)

def outer (e : ℝ) (j : Band.EnergyIndex v T e) : Fin (p+1) → Label s :=
  Fin.cons (columnLabel V e j) O

def low (n : ℕ) (w : Mesh q) (y : Mesh p) : B :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
    output a M V j P n w * joint a M (batch (outer V O e j) n) (Fin.cons 0 (sites y))

def high (n : ℕ) (w : Mesh q) (y : Mesh p) : B :=
  joint a M (Fin.cons (V.high (groupedSeries s (indices q) (batch P n) (sites w)))
    (batch O n) : Fin (p+1) → Test) (Fin.cons 0 (sites y))

theorem split (n : ℕ) (w : Mesh q) (y : Mesh p) :
    joint a M (batch (Fin.append P O) n) (Fin.append (sites w) (sites y)) =
      high a M V P O n w y + low a M V P O n w y := by
  have hb : batch (Fin.append P O) n = Fin.append (batch P n) (batch O n) := by
    funext i
    cases i using Fin.addCases
    · simp only [batch,Fin.append_left]
    · simp only [batch,Fin.append_right]
  rw [hb,joint_group,Smooth.slot_split a M V,Smooth.low_expansion a M V n]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_)
  have he : batch (outer V O e j) n =
      (Fin.cons ((columnLabel V e j).input n) (batch O n) : Fin (p+1) → Test) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
