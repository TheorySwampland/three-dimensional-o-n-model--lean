module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Compact

/-! The measured inversion defect can be taken entirely in the
original spin ensemble. Each degree uses one nonnegative character,
with the first half of the insertions positive and the rest negative.
The normalizing factor is an integer power of one axis correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Stress.Fusion.Charge (signs)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ} {m : ℕ}

def positive (ν : State) (y : Config 2 (m+m)) (j : ℕ) :=
  let x := Collision.cell (mesh j) ∘ y
  (siteMoment ν ((plus (signs m m)).map x) ((minus (signs m m)).map x)).re

def defect (ν : State) (y : Config 2 (m+m)) (j : ℕ) :=
  positive ν (positions y) j - FirstZero.Ball.weight (axisIndex ν j) y * positive ν y j

def Test (ν : State) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ x : Config 2 (m+m), Function.Injective x ∧ Away x ∧
    ∀ᶠ y in 𝓝 x, Tendsto (fun j => defect ν y j / (axial ν (j+1) / 2) ^ m) atTop (𝓝 0)

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem nonneg (y : Config 2 (m+m)) (j : ℕ) : 0 ≤ positive ν y j :=
  siteMoment_nonneg hν _ _

theorem normalized (y : Config 2 (m+m)) (j : ℕ) :
    channel (sites ν j) (signs m m) y = positive ν y j / (axial ν (j+1) / 2) ^ m := by
  have hp := half_pos (axial_pos hν (j+1))
  have he : (Real.sqrt (axial ν (j+1) / 2))⁻¹ ^ (m+m) = ((axial ν (j+1) / 2) ^ m)⁻¹ := by
    rw [← two_mul, pow_mul, inv_pow, Real.sq_sqrt hp.le, inv_pow]
  rw [sites_eq, channel_eq hν, he, ← div_eq_inv_mul]
  rfl

theorem defect_eq (y : Config 2 (m+m)) (j : ℕ) :
    channel (sites ν j) (signs m m) (positions y) -
        FirstZero.Ball.weight (axisIndex ν j) y * channel (sites ν j) (signs m m) y =
      defect ν y j / (axial ν (j+1) / 2) ^ m := by
  rw [normalized hν, normalized hν, defect, sub_div, mul_div_assoc]

theorem test_iff_balanced : Test ν ↔ Balanced (sites ν) (axisIndex ν) := by
  simp only [Test, Balanced, defect_eq hν]

theorem test_iff (hS : IsRawField S) (hp : p ≠ 0) (hg : Growth ν η) :
    Test ν ↔ Measured ν S p :=
  (test_iff_balanced hν).trans (balanced_axis_iff hg hν hS hp)

theorem Test.primary (h : Test ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S p) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) ∧
      1/2 < index Q ∧ index Q < 3/4 ∧
      Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) (index Q) := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν ht
  have hw : AxisTest ν := (axis_iff hg hν hS hp).mpr ((test_iff hν hS hp hg).mp h)
  obtain ⟨hs, hc⟩ := hw.primary hg hν hS hp hQ
  exact ⟨hs, hc, hw.orders hν hS hp ht hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
