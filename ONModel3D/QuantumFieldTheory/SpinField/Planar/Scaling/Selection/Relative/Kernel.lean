module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Pattern

/-! A pair of marks in a common finite report. The dependence of
either mark on the direction of variation uses a finite list of
cylinders. The joint probability and both marks are specialized by
the same change of coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module
open scoped Classical

structure Kernel (A R : Type) where
  input : Finset Site
  joint : Finset Site
  left : (↥joint → A) → (↥input → A) → R
  right : (↥joint → A) → (↥input → A) → R

variable {A R S : Type} [Fintype A] [CommRing R] [CommRing S]

def testColumn (D : Finset Site) (d : (↥D → A) → R) : (Pattern A → R) →ₗ[R] R where
  toFun x := ∑ v, d v * x ⟨D,v⟩
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

theorem testColumn_apply (D : Finset Site) (d : (↥D → A) → R) (x : Pattern A → R) :
    testColumn D d x = ∑ v, d v * x ⟨D,v⟩ := rfl

namespace Kernel

variable (H : Kernel A R)

def pair (p : Pattern A → R) : (Pattern A → R) →ₗ[R] (Pattern A → R) →ₗ[R] R :=
  ∑ v : ↥H.joint → A, p ⟨H.joint,v⟩ •
    ((testColumn H.input (H.left v)).smulRight (testColumn H.input (H.right v)) +
     (testColumn H.input (H.right v)).smulRight (testColumn H.input (H.left v)))

theorem pair_apply (p x y : Pattern A → R) :
    H.pair p x y = ∑ v, p ⟨H.joint,v⟩ *
      (testColumn H.input (H.left v) x * testColumn H.input (H.right v) y +
       testColumn H.input (H.right v) x * testColumn H.input (H.left v) y) := by
  simp only [pair,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smulRight_apply,smul_eq_mul]

theorem pair_swap (p x y : Pattern A → R) : H.pair p x y = H.pair p y x := by
  rw [pair_apply,pair_apply]
  refine Finset.sum_congr rfl fun v _ => congrArg (_ * ·) ?_
  rw [add_comm,mul_comm _ (testColumn _ (H.left v) y),
    mul_comm _ (testColumn _ (H.right v) y)]

def changeRing (φ : R →+* S) : Kernel A S where
  input := H.input
  joint := H.joint
  left v := φ ∘ H.left v
  right v := φ ∘ H.right v

theorem map_pair (φ : R →+* S) (p x y : Pattern A → R) :
    φ (H.pair p x y) = (H.changeRing φ).pair (φ ∘ p) (φ ∘ x) (φ ∘ y) := by
  simp only [pair_apply,testColumn_apply,changeRing,Function.comp_apply,map_sum,map_mul,map_add]

end Kernel

variable [MeasurableSpace A]

theorem test_read (D : Finset Site) (d : (↥D → A) → ℝ) (q : Letters A) :
    testColumn D d (frequency q) = (Detector.mk D d).read q := by
  simp only [testColumn_apply,frequency,Detector.read,Detector.eval,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_read [MeasurableSingletonClass A] (H : Kernel A ℝ) (q : Letters A)
    (x y : Pattern A → ℝ) :
    H.pair (frequency q) x y =
      ∫ z, (testColumn H.input (H.left (H.joint.restrict z)) x *
          testColumn H.input (H.right (H.joint.restrict z)) y +
        testColumn H.input (H.right (H.joint.restrict z)) x *
          testColumn H.input (H.left (H.joint.restrict z)) y) ∂q.toMeasure := by
  let D := fun v => testColumn H.input (H.left v) x * testColumn H.input (H.right v) y +
    testColumn H.input (H.right v) x * testColumn H.input (H.left v) y
  rw [show (∫ z, D (H.joint.restrict z) ∂q.toMeasure) =
    (Detector.mk H.joint D).read q from ((Detector.mk _ D).read_eq_integral q).symm]
  simp only [Kernel.pair_apply,frequency,Detector.read,Detector.eval,smul_eq_mul,D]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
