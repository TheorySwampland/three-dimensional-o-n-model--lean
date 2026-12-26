module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

/-! Moving reflection from the configurations to the charged labels and
the dose converts each reflected entry into a single physical integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable (i : Fin 3) (k : ℤ)

theorem product_mirror (P N : Legs) (z : Reflect.Pair) :
    product (Reflect.mirror i k z) P N = product z (mirrorLegs i k P) (mirrorLegs i k N) := by
  have he : spin (angles z) ∘ (fun a : Bool × Site => (a.1,axisReflection i k a.2)) =
      spin (angles (Reflect.mirror i k z)) := by
    funext a
    rcases a with ⟨(_|_),x⟩ <;> rfl
  simp only [product, mirrorLegs, List.map_map, he]

theorem action_mirror (v : Dose) (z : Reflect.Pair) :
    action v (angles (Reflect.mirror i k z)) = action (mirrorDose i k v) (angles z) := by
  have h : Function.Involutive (axisReflection i k) := fun x => by simp [axisReflection]
  rw [action, action, mirrorDose_support, Finset.sum_image h.injective.injOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mirrorDose_apply, h x]
  rfl

theorem tilt_mirror (v : Dose) (z : Reflect.Pair) :
    tilt v (angles (Reflect.mirror i k z)) = tilt (mirrorDose i k v) (angles z) :=
  congrArg Real.exp (action_mirror i k v z)

theorem test_mirror (v : Dose) (P N : Legs) (z : Reflect.Pair) :
    test v P N (Reflect.mirror i k z) =
      test (mirrorDose i k v) (mirrorLegs i k P) (mirrorLegs i k N) z := by
  rw [test, test, product_mirror, tilt_mirror]

/-- The conjugation exchanges exactly the two lists on the reflected side. -/
theorem form_test (ν : State) (i : Fin 3) (k : ℤ) (v w : Dose) (P N Q R : Legs) :
    Reflect.form ν i k (test v P N) (test w Q R) =
      physical ν (mirrorDose i k v + w) (mirrorLegs i k N ++ Q) (mirrorLegs i k P ++ R) := by
  simp only [Reflect.form, physical_test, test_mirror, test_conj, test_mul]

variable {ν : State}

theorem physical_mirror (hν : IsFreeBoundaryState betaChi ν)
    (i : Fin 3) (k : ℤ) (v : Dose) (P N : Legs) :
    physical ν (mirrorDose i k v) (mirrorLegs i k P) (mirrorLegs i k N) =
      physical ν v P N := by
  rw [physical_test, physical_test, ← Reflect.integral_mirror hν i k (fun z => (test v P N z).re)]
  simp only [test_mirror]

theorem mass_mirror (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) (v : Dose) :
    mass ν (mirrorDose i k v) = mass ν v :=
  physical_mirror hν i k v [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
