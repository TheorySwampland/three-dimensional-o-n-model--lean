module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
import ONModel3D.StatisticalMechanics.Prism.Volume

/-! The two end fields on a finite free region. The cross moment includes
both field strengths. On the standard cylinder it agrees with the quotient
of free expectations in the definition of the twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory NonGaussian StatisticalMechanics LeeYang
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open Stiffness.Slab (act kernel)

abbrev graph (Λ : Finset Site) := Bridge.freeGraph betaChi_pos.le Λ

def action (Λ : Finset Site) (w : ↥Λ → ℝ) : Pattern 2 Λ → ℝ :=
  act 0 (graph Λ).left (graph Λ).right (graph Λ).coupling w

def transverse (Λ : Finset Site) (w : ↥Λ → ℝ) : ↥Λ → ↥Λ → ℝ :=
  kernel (N := 2) 0 1 (graph Λ).left (graph Λ).right (graph Λ).coupling w

/-- The mixed angular response of two fields with free exterior. -/
def cross (Λ : Finset Site) (f g : ↥Λ → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * g y * transverse Λ (f + g) x y

/-- The full strength of a fixed end on the indicated slice. -/
def face (Λ : Finset Site) (t : ℤ) (x : ↥Λ) : ℝ :=
  if x.val 0 = t then betaChi else 0

variable {Λ : Finset Site} {f g : ↥Λ → ℝ}

theorem face_nonneg (t : ℤ) (x : ↥Λ) : 0 ≤ face Λ t x :=
  ite_nonneg betaChi_pos.le le_rfl

theorem transverse_nonneg (w : ↥Λ → ℝ) (x y : ↥Λ) : 0 ≤ transverse Λ w x y :=
  Stiffness.Slab.kernel_nonneg (by decide) (graph Λ).nonneg x y

theorem cross_nonneg (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ cross Λ f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hf x) (hg y)) (transverse_nonneg _ _ _)

theorem continuous_action (w : ↥Λ → ℝ) : Continuous (action Λ w) :=
  Stiffness.Slab.continuous_act _ _ _ _ _

theorem weight_action (w : ↥Λ → ℝ) (η : Pattern 2 Λ) :
    Real.exp (action Λ w η) = weight betaChi Λ 0 η * Real.exp (projection w 0 η) := by
  rw [action, act, Real.exp_add, ← Prism.freeWeight_fill betaChi Λ PhaseDiagram.XY.aligned,
    Prism.freeWeight_eq_sum, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine congrArg (· * _) (congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_))
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  simp only [fillRegion, dite_eq_left hx, dite_eq_left hy]
  rfl

theorem cross_eq_mean (f g : ↥Λ → ℝ) :
    cross Λ f g = mean (action Λ (f + g)) (fun η => projection f 1 η * projection g 1 η) := by
  have hm := Stiffness.Slab.mean_double (continuous_action (f + g))
    (F := fun x y η => (η x).val 1 * (η y).val 1)
    (fun x y => (ExternalField.Decay.continuous_coord x 1).mul
      (ExternalField.Decay.continuous_coord y 1)) (fun x y => f x * g y)
  refine hm.symm.trans (congrArg _ (funext fun η => ?_))
  rw [projection, projection, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem projection_face (R : ℕ) (t : ℤ) (j : Fin (2 : ℕ+)) (η : Pattern 2 (standardCylinder R)) :
    projection (N := 2) (face (standardCylinder R) t) j η = betaChi * faceSum R t j η := by
  simp [projection, face, faceSum, Finset.mul_sum, ite_mul, mul_ite]

/-- Zero exterior vectors in the free law remove precisely the crossing bonds.
The two additional fields contribute the endpoint weight once. -/
theorem standard_eq (R : ℕ) :
    standardCurvature R =
      cross (standardCylinder R) (face _ R) (face _ (-(R : ℤ))) := by
  let Λ := standardCylinder R
  let w := fun η : Pattern 2 Λ =>
    Real.exp (betaChi * (faceSum R R 0 η + faceSum R (-(R : ℤ)) 0 η))
  let f := face Λ R
  let g := face Λ (-(R : ℤ))
  have hw (η : Pattern 2 Λ) : Real.exp (action Λ (f + g) η) = weight betaChi Λ 0 η * w η := by
    rw [weight_action]
    have hp : projection (f + g) 0 η = projection f 0 η + projection g 0 η := by
      simp only [projection, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hp]
    dsimp only [f, g, Λ, w]
    rw [projection_face R, projection_face R, ← mul_add]
    rfl
  have hn (η : Pattern 2 Λ) :
      projection f 1 η * projection g 1 η * Real.exp (action Λ (f + g) η) =
        betaChi ^ 2 * (w η * faceSum R R 1 η * faceSum R (-(R : ℤ)) 1 η *
          weight betaChi Λ 0 η) := by
    rw [hw]
    dsimp only [f, g, Λ]
    rw [projection_face R, projection_face R]
    ring!
  have hd (η : Pattern 2 Λ) :
      Real.exp (action Λ (f + g) η) = w η * weight betaChi Λ 0 η :=
    (hw η).trans (mul_comm _ _)
  rw [cross_eq_mean]
  change betaChi ^ 2 *
      finiteExpectation betaChi Λ 0
        (fun η => w η * faceSum R R 1 η * faceSum R (-(R : ℤ)) 1 η) /
        finiteExpectation betaChi Λ 0 w =
    mean (action Λ (f + g)) (fun η => projection f 1 η * projection g 1 η)
  rw [mean, LeeYang.partition, show (fun η =>
    projection f 1 η * projection g 1 η * Real.exp (action Λ (f + g) η)) = _ from funext hn,
    integral_const_mul]
  simp only [hd, finiteExpectation]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (StatisticalMechanics.partition_pos
    (N := 2) betaChi Λ 0).ne']

theorem standard_nonneg (R : ℕ) : 0 ≤ standardCurvature R := by
  rw [standard_eq]
  exact cross_nonneg (face_nonneg _) (face_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
