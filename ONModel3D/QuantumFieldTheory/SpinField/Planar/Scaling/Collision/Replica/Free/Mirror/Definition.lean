module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero.Integral

/-! Complex spin observables with real finite-support tilt, and reflection
of their sites with the copy and the sign of each leg unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped ComplexConjugate

/-- The two lists encode positive and negative horizontal charges. -/
def test (v : Dose) (P N : Legs) (z : Reflect.Pair) : ℂ :=
  product z P N * (tilt v (angles z) : ℂ)

def mirrorDose (i : Fin 3) (k : ℤ) (v : Dose) : Dose :=
  v.mapDomain (axisReflection i k)

def mirrorLegs (i : Fin 3) (k : ℤ) (P : Legs) : Legs :=
  P.map fun a => (a.1, axisReflection i k a.2)

variable (i : Fin 3) (k : ℤ)

theorem mirrorDose_apply (v : Dose) (x : Site) :
    mirrorDose i k v x = v (axisReflection i k x) :=
  Finsupp.mapDomain_equiv_apply (f := Function.Involutive.toPerm (axisReflection i k)
    (fun _ => by simp [axisReflection])) v x

theorem mirrorDose_support (v : Dose) :
    (mirrorDose i k v).support = v.support.image (axisReflection i k) :=
  Finsupp.mapDomain_support_of_injective
    (show Function.Involutive (axisReflection i k) from fun _ => by simp [axisReflection]).injective _

@[simp] theorem mirrorDose_mirrorDose (v : Dose) :
    mirrorDose i k (mirrorDose i k v) = v := by
  ext x
  simp [mirrorDose_apply, axisReflection]

@[simp] theorem mirrorDose_zero : mirrorDose i k 0 = 0 := by
  ext x
  simp [mirrorDose_apply]

theorem mirrorDose_add (v w : Dose) :
    mirrorDose i k (v + w) = mirrorDose i k v + mirrorDose i k w := by
  ext x
  simp [mirrorDose_apply]

theorem mirrorDose_smul (r : ℝ) (v : Dose) :
    mirrorDose i k (r • v) = r • mirrorDose i k v := by
  ext x
  simp [mirrorDose_apply]

@[simp] theorem mirrorLegs_mirrorLegs (P : Legs) :
    mirrorLegs i k (mirrorLegs i k P) = P := by
  simp [mirrorLegs, Function.comp_def, axisReflection]

@[simp] theorem mirrorLegs_nil : mirrorLegs i k [] = [] := rfl

theorem mirrorLegs_append (P Q : Legs) :
    mirrorLegs i k (P ++ Q) = mirrorLegs i k P ++ mirrorLegs i k Q :=
  List.map_append

theorem continuous_test (v : Dose) (P N : Legs) : Continuous (test v P N) :=
  (continuous_product P N).mul (Complex.continuous_ofReal.comp
    ((continuous_tilt v).comp continuous_angles))

theorem test_conj (v : Dose) (P N : Legs) (z : Reflect.Pair) :
    conj (test v P N z) = test v N P z := by
  rw [test, test, map_mul, Complex.conj_ofReal, product_comm z P N]

theorem test_mul (v w : Dose) (P N Q R : Legs) (z : Reflect.Pair) :
    test v P N z * test w Q R z = test (v + w) (P ++ Q) (N ++ R) z := by
  rw [test, test, test, product_append, tilt_add, Complex.ofReal_mul, mul_mul_mul_comm]

theorem physical_test (ν : State) (v : Dose) (P N : Legs) :
    physical ν v P N = ∫ z, (test v P N z).re ∂ν.toMeasure.prod ν.toMeasure :=
  physical_eq ν v P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
