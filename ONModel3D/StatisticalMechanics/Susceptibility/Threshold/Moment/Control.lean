module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Retain the complete smaller free box when changing the ambient law.
Both comparisons use the same constant at every centre, with arbitrary
outer shape for finite free graphs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar Planar.Scaling Planar.Scaling.Thermal
open PhaseDiagram MeasureTheory
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open Thermal.Infrared.Panel.White.Spatial.Reference (finite_box dominates_box)
open Stress.Fixed.Construction.WallGate (heatedPinning)
open Synchronous (Reading)
open Line (moveBy)

structure Control (β : ℝ) (n : ℕ) (C : ℝ) : Prop where
  start : 1 ≤ n
  cost : 1 ≤ C
  finite : ∀ {r : ℕ} {a : Site} {Λ : Finset Site}, n ≤ r → move a (box (4*r)) ⊆ Λ →
    Dominates (XY.freeLaw β Λ) (XY.freeLaw β (move a (box (4*r)))) (move a (box r)) C
  full : ∀ {r : ℕ} (a : Site), n ≤ r →
    Dominates (XY.freeState β) (XY.freeLaw β (move a (box (4*r)))) (move a (box r)) C

theorem compare :
    ∃ n : ℕ, ∃ C > (0:ℝ), ∀ {β ν}, Detect.Row β ν → Control β n C := by
  obtain ⟨D,hD,h⟩ := heatedPinning Current.bounded_twist
  refine ⟨1,max 1 D,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro β ν hν
  let b : Length.Band := ⟨β,hν.band⟩
  refine ⟨le_rfl,le_max_left ..,?_,?_⟩
  · exact fun {_ _ _} hr hΛ =>
      (finite_box b hr hD (h β hν.pos.le hν.le _ hr).1 hΛ XY.aligned).weaken (le_max_right ..)
  · exact fun {_} _ hr =>
      (dominates_box b hr hD (h β hν.pos.le hν.le _ hr).1).weaken (le_max_right ..)

theorem freeCube_eq (β : ℝ) (r : ℕ) :
    Detect.freeCube β r = XY.freeLaw β (box (4*r)) := by
  rw [XY.freeLaw, Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  rfl

theorem integral_move (β : ℝ) (r p : ℕ) (a : Site) (X : Reading) :
    (∫ σ, |moveBy a X σ|^p ∂(XY.freeLaw β (move a (box (4*r)))).toMeasure) =
      ∫ σ, |X σ|^p ∂(Detect.freeCube β r).toMeasure := by
  rw [XY.freeLaw, Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  exact Detect.shifted_integral (F := fun σ => |X σ|^p) (X.continuous.abs.pow p).measurable a _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
