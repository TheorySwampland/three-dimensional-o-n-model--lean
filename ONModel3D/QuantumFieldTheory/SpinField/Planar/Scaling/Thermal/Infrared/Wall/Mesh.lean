module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit

/-! Concentric walls read at the integer radius of the actual mesh.
Both endpoints use the original row, and changing to the outer length
unit only dilates the joint configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Endpoint (outerWidth centers pairing)
open Stress.Insertion.Radial (Word energy)
open Infrared.Endpoint (unit unit_val)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Δ : ℝ}

def width (a : Spacing) : ℕ+ := ⟨meshRadius a,meshRadius_pos a⟩

theorem grows (ha : Vanishing a) : Tendsto (fun i => width (a i)) atTop atTop :=
  tendsto_atTop.mpr fun n => (meshRadius_tendsto ha).eventually (eventually_ge_atTop n.val)

theorem adjusted (ha : Vanishing a) :
    Tendsto (fun i => (a i).val * (width (a i)).val) atTop (𝓝 1) := by
  refine (Reheat.distance_limit ha zero_lt_one).congr' ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with i hi
  simp only [width,meshRadius_eq_floor hi,Reheat.distance,one_mul]
  rfl

theorem ratio_limit (ha : Vanishing a) (n : ℕ) :
    Tendsto (fun i => (a i).val / (inverseWidth (outerWidth (width (a i)) n)).val)
      atTop (𝓝 ((256:ℝ)^n)) := by
  have ht := (adjusted ha).const_mul ((256:ℝ)^n)
  rw [mul_one] at ht
  refine ht.congr fun i => ?_
  change _ = (a i).val / ((256^n * (width (a i)).val : ℕ):ℝ)⁻¹
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_inv_eq_mul,mul_left_comm]

def joint (p : ℕ+) (n : ℕ) (x y : Word) :=
  Fin.append (centers (outerWidth p n) ((256:ℝ) • x.outer)) (centers p y.point)

def points (n : ℕ) (x y : Word) :=
  Fin.append ((256:ℝ) • x.outer) (((1/256:ℝ)^n) • y.point)

theorem distinct (n : ℕ) (x y : Word) : Function.Injective (points n x y) :=
  Visible.Endpoint.joint_distinct x y (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem positions (ha : Vanishing a) (n : ℕ) (x y : Word) :
    Tendsto (fun i => position (a i) ∘ joint (width (a i)) n x y) atTop
      (𝓝 (((256:ℝ)^n) • points n x y)) := by
  have he := (Visible.Endpoint.joint_positions n x y).comp (grows ha)
  refine ((ratio_limit ha n).smul he).congr fun i => ?_
  funext j
  exact (Magnetic.position_change (inverseWidth (outerWidth (width (a i)) n))
    (a i) (joint (width (a i)) n x y j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
