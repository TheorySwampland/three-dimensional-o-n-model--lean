module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Moved
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Reading
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested

/-! A normalized lattice spin in a sequence of observation frames.
The sign chosen for the square root in the frame has no effect on
the prediction moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Heated.Rigid.Truncate (high)
open Pairing (unit)
open NonGaussian (betaChi)

variable {β : ℝ}
local notation "ν" => XY.freeState β

open QFTInfra.LatticeMaximalCorrelation (incr shift_smul)

variable {F : ℕ → Determinant.Frame} {R : ℕ → ℕ}

theorem differences_smul (I : List (Fin 3)) (t : ℝ) (X : Observable) :
    differences I (t • X) = t • differences I X := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [differences,differences,ih,incr,incr,shift_smul,smul_sub]

theorem scale_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (hs : Determinant.Scale β F R) (J : ℕ) (hJ : 1 ≤ J) (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      high β p (differences I (Step.spin (F i).a k)) (R i/J) ≤ C / (R i:ℝ)^I.length := by
  obtain ⟨C,hC,h⟩ := at_div hν ha J hJ p m hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hs.grow.eventually h,hs.unit] with i hi hu k I hI
  have he : |(F i).a| = unit ν (R i) := by rw [unit,← hu,Real.sqrt_sq_eq_abs]
  have hx : (Step.spin (F i).a k : Observable) =
      (F i).a⁻¹ • (fun σ : SpinConfiguration 2 => (σ 0).val k) := by
    funext σ
    exact (inv_mul_eq_div ..).symm
  rw [hx,differences_smul,Heated.Rigid.Ground.high_smul _ _ hp,abs_inv,he,
    inv_mul_le_iff₀ (positive hν (R i))]
  exact (hi k I hI).trans_eq (by ring)

theorem scale (hs : Determinant.Scale betaChi F R)
    (J : ℕ) (hJ : 1 ≤ J) (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      high betaChi p (differences I (Step.spin (F i).a k)) (R i/J) ≤ C / (R i:ℝ)^I.length :=
  scale_at critical Determinant.axial_power hs J hJ p hp m

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg
