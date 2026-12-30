module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Local

/-! The low terms of the finite-grid identity converge, in the
stationary quotient, to the product of a local output coefficient
and the kernel with a single output label at the origin. -/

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
open Selection.Return.Local.Response (Settles)

variable (V : Spectrum s T) (P : Fin q → Label s) (O : Fin p → Label s)

def direct (x : Cloud q) (y : Cloud p) : B :=
  kernel a M (Fin.append P O) (region (Fin.append x y))

def expansion (x : Cloud q) (y : Cloud p) : B :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
    outputKernel a M V j P (region x) * kernel a M (outer V O e j) (region (origin y))

variable (h : Available s) {x : Cloud q} {y : Cloud p}
include h

theorem direct_limit (hxy : Function.Injective (Fin.append x y)) :
    Settles (fun n => joint a M (batch (Fin.append P O) n)
      (Fin.append (sites (snap m n x)) (sites (snap m n y)))) (direct a M P O x y) := by
  intro L
  refine (Smooth.kernel_tendsto a M h (Fin.append P O) L
    (show region (Fin.append x y) ∈ separated _ from hxy)).congr fun n => ?_
  dsimp only
  rw [Smooth.gridRead,← snap_append]
  rfl

theorem outer_limit (hy : Function.Injective (origin y)) (e : ℝ) (j : Band.EnergyIndex v T e) :
    Settles (fun n => joint a M (batch (outer V O e j) n) (Fin.cons 0 (sites (snap m n y))))
      (kernel a M (outer V O e j) (region (origin y))) := by
  intro L
  refine (Smooth.kernel_tendsto a M h _ L (show region (origin y) ∈ separated _ from hy)).congr
    fun n => ?_
  dsimp only
  rw [← snap_origin]
  rfl

theorem low_limit (hx : Function.Injective x) (hy : Function.Injective (origin y)) :
    Settles (fun n => low a M V P O n (snap m n x) (snap m n y)) (expansion a M V P O x y) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hi (e : ℝ) (j : Band.EnergyIndex v T e) :
      Settles (fun n => output a M V j P n (snap m n x)) (outputKernel a M V j P (region x)) :=
    fun L => Smooth.output_tendsto a M V h j P L (show region x ∈ separated _ from hx)
  exact Settles.sum (J := Band.levels v T) fun e _ => Settles.sum (J := univ) fun j _ =>
    (hi e j).mul (outer_limit a M V O h hy e j)

theorem high_limit (hxy : Function.Injective (Fin.append x y))
    (hy : Function.Injective (origin y)) (L : Dual ℝ B) :
    Tendsto (fun n => L (high a M V P O n (snap m n x) (snap m n y))) atTop
      (𝓝 (L (direct a M P O x y - expansion a M V P O x y))) := by
  rw [map_sub]
  have hx := (Fin.append_injective_iff.mp hxy).1
  refine ((direct_limit a M P O h hxy L).sub (low_limit a M V P O h hx hy L)).congr
    fun n => ?_
  dsimp only
  rw [split a M V,map_add,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
