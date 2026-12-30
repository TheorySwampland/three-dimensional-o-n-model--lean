module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A pair of interior legs is bounded in magnetic units by the integrable angular kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open Stress.Shear.Net.Quadrature (tile)
open Uniqueness.Rank.Radial.Angular.Lattice (gap gap_one)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)

include hd in
theorem scaled_pair :
    ∃ α C : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < C ∧ ∀ᶠ i in atTop, ∀ x y : Point 2, x ≠ y →
      m.unit r i^2 * pairCost (m.β i) (2*m.u i) (tile (m.a i) y) (tile (m.a i) x) ≤
        C * gap α x y := by
  obtain ⟨η,hη,c,hc,C,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨α,B,hα,hα',hB,hk⟩ := Infrared.Moving.Kernel.scaled m.realized hg hη hc hC
  obtain ⟨A,hA,ha⟩ := m.uniform_arm r hd (by norm_num : (0:ℝ) < 2)
  refine ⟨α,B + 2*A^2,hα,hα',by positivity,?_⟩
  filter_upwards [hk,ha 1 zero_lt_one] with i hi hu x y hxy
  have hf : ⌊(2:ℝ)*1*m.u i⌋₊ = 2*m.u i := by
    rw [show (2:ℝ)*1*m.u i = ((2*m.u i:ℕ):ℝ) by push_cast; ring,Nat.floor_natCast]
  rw [hf,Real.one_rpow,one_mul] at hu
  have hm : m.unit r i * reach (m.β i) (2*m.u i) ≤ A := hu
  have hn := mul_nonneg (m.unit_pos r i).le (reach_nonneg (m.rows i).pos.le (2*m.u i))
  have hq : m.unit r i^2 * NonGaussian.twoPoint (m.law i)
      (tile (m.a i) y - tile (m.a i) x) ≤ B * gap α x y := by
    rw [unit,hd.unit]
    exact hi x y hxy
  rw [pairCost,mul_add,add_mul]
  refine add_le_add hq ?_
  rw [mul_left_comm,← mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hn hm 2).trans
    (le_mul_of_one_le_right (sq_nonneg A) (gap_one ..))) zero_le_two

theorem mass_bound {D : Set (Point 2)} (hD : IsCompact D)
    (hd' : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1) (Δ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ D, Buffer.mass Δ z ≤ B := by
  have hc : ContinuousOn (Buffer.mass Δ) D := by
    intro z hz
    exact (continuous_radius.continuousAt.rpow_const
      (Or.inl (radius_pos (hd' z hz).1).ne')).continuousWithinAt
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hc
  exact ⟨max 0 B,le_max_left ..,fun z hz =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hB z hz).trans (le_max_right ..)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
