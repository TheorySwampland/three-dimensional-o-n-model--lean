module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Sum

/-! The reflected Cauchy estimate in physical variables. The two local
tests can carry unrelated signed doses and lists of charges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open NonGaussian

variable {ν : State} {i : Fin 3} {k : ℤ} {v w : Dose} {P N Q R : Legs}

theorem test_cauchy (hν : IsFreeBoundaryState betaChi ν)
    (hF : Reflect.Local {x | k ≤ 2 * x i} (test v P N))
    (hG : Reflect.Local {x | k ≤ 2 * x i} (test w Q R)) :
    physical ν (mirrorDose i k v + w) (mirrorLegs i k N ++ Q) (mirrorLegs i k P ++ R) ^ 2 ≤
      physical ν (mirrorDose i k v + v) (mirrorLegs i k N ++ P) (mirrorLegs i k P ++ N) *
      physical ν (mirrorDose i k w + w) (mirrorLegs i k R ++ Q) (mirrorLegs i k Q ++ R) := by
  simpa only [form_test] using Reflect.cauchy hν hF hG

theorem test_cauchy_below (hν : IsFreeBoundaryState betaChi ν)
    (hF : Reflect.Local {x | 2 * x i ≤ k} (test v P N))
    (hG : Reflect.Local {x | 2 * x i ≤ k} (test w Q R)) :
    physical ν (mirrorDose i k v + w) (mirrorLegs i k N ++ Q) (mirrorLegs i k P ++ R) ^ 2 ≤
      physical ν (mirrorDose i k v + v) (mirrorLegs i k N ++ P) (mirrorLegs i k P ++ N) *
      physical ν (mirrorDose i k w + w) (mirrorLegs i k R ++ Q) (mirrorLegs i k Q ++ R) := by
  simpa only [form_test] using Reflect.cauchy_below hν hF hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
