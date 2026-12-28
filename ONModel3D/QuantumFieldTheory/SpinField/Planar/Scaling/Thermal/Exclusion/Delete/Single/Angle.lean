module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Switch
import Mathlib.Tactic.FinCases

/-! Either colour can be made transverse by a common change of angular
coordinates, preserving the entire Gibbs law, including variable
couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open LayerBridge.Twist (graphWeight)
open Stress.Fixed.Construction.WallGate (region mem_region )
open Arm.Uncolored (flip reflect turn)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Stress.Fixed.Construction.WallGate.Angle (start stop)

variable {Λ : Finset Site}

def rotate (i : Fin 2) (a : ↥Λ → Circle) : ↥Λ → Circle :=
  if i = 0 then turn a else a

def read (i : Fin 2) (a : ↥Λ → Circle) : SpinConfiguration 2 :=
  Ring.Endpoint.spin Λ (rotate i a)

theorem continuous_read (Λ : Finset Site) (i : Fin 2) :
    Continuous (read (Λ := Λ) i) := by
  apply (Ring.Endpoint.continuous_spin Λ).comp (f := rotate i)
  have h : (rotate (Λ := Λ) i) = if i = 0 then turn else id := by
    funext a
    unfold rotate
    split <;> rfl
  rw [h]
  split
  · exact Arm.Uncolored.continuous_turn
  · exact continuous_id

theorem coord (a : ↥Λ → Circle) (x : ↥Λ) (i j : Fin 2) :
    (read i a x.val).val j = if j = i then XY.im (a x) else XY.re (a x) := by
  rw [← Arm.Uncolored.coord_point]
  have he : XY.point (read i a x.val) = rotate i a x := by
    rw [read, Ring.Endpoint.spin, fillRegion, dite_eq_left x.property]
    exact XY.point.apply_symm_apply _
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp [rotate, turn, Pi.div_apply, Arm.Uncolored.coord_turn, Arm.Uncolored.coord_zero,
      Arm.Uncolored.coord_one]

theorem vertical (a : ↥Λ → Circle) (x : ↥Λ) (i : Fin 2) :
    (read i a x.val).val i = XY.im (a x) := by rw [coord, ite_eq_left rfl]

theorem read_eq (a b : ↥Λ → Circle) (x : ↥Λ) (i : Fin 2) (h : a x = b x) :
    read i a x.val = read i b x.val := by
  apply Subtype.ext
  ext j
  exact (coord a x i j).trans (by rw [h]; exact (coord b x i j).symm)

theorem coord_flip (g : ↥Λ → ↥Λ) (r : ↥Λ → Bool) (a : ↥Λ → Circle)
    (x : ↥Λ) (i j : Fin 2) :
    (read i (flip g r a) x.val).val j =
      (read i a x.val).val j * (if j = i then sign (r (g x)) else 1) := by
  rw [coord, coord, Arm.Uncolored.flip, Arm.Uncolored.im_reflect, Arm.Uncolored.re_reflect]
  split <;> simp

theorem read_global (a : ↥Λ → Circle) (x : ↥Λ) (i j : Fin 2) :
    (read i a⁻¹ x.val).val j = (read i a x.val).val j * (if j = i then -1 else 1) := by
  rw [coord, coord]
  split <;> simp [XY.re, XY.im]

theorem read_average (J : ↥(internalBonds Λ) → ℝ) (i : Fin 2)
    (F : SpinConfiguration 2 → ℝ) :
    LayerBridge.Twist.average (graphWeight (start Λ) (stop Λ) J) (fun a => F (read i a)) =
      LayerBridge.Twist.average (graphWeight (start Λ) (stop Λ) J) (fun a => F (Ring.Endpoint.spin Λ a)) := by
  by_cases hi : i = 0
  · simp only [read, rotate, ite_eq_left hi]
    exact Arm.Uncolored.average_div _ _ _ _ (fun a => F (Ring.Endpoint.spin Λ a))
  · simp only [read, rotate, ite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
