module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Definition

/-! Normalize each physical test separately before applying the reflected
pairing. Both sides of a finite sum may have different list lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica Reflect
open Free (Dose Legs test test_local continuous_test test_conj test_mirror form_test
  mirrorLegs_mirrorLegs mirrorDose_zero)
open scoped ComplexConjugate

/-- Move the inner word to the side of the exterior data. Conjugation
undoes the sign exchange when the reflected pairing is evaluated. -/
def innerTest (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Legs)
    (w : Reflect.Pair) : ℂ :=
  spinUnit z n ^ (U.length + V.length) • conj (test 0 U V (mirror i k w))

variable {K J : Type} {ν : State} {i : Fin 3} {k : ℤ} {above : Bool}
  {f : K → Dose} {s : Finset K} {P N U V : Legs}

/-- The separate single-dose vacuum factors belong to the exterior test. -/
def outerTest (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose) (s : Finset K)
    (P N : Legs) (w : Reflect.Pair) : ℂ :=
  (spinUnit z n ^ (P.length + N.length) / Layer.vacuum ν f s) • test (Layer.total f s) P N w

theorem continuous_innerTest (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Legs) :
    Continuous (innerTest z n i k U V) :=
  (continuous_const_smul _).comp (Complex.continuous_conj.comp
    ((continuous_test 0 U V).comp (continuous_mirror i k)))

theorem innerTest_local (z : UnitFn) (n : ℕ) (hi : inside (side i k (!above)) U V) :
    Local (side i k above) (innerTest z n i k U V) := by
  have ht := test_local (v := 0) (by simp) hi.1 hi.2
  cases above
  · exact ht.mirror_below.conj.smul _
  · exact ht.mirror_above.conj.smul _

theorem outerTest_local (ν : State) (z : UnitFn) (n : ℕ) (he : inside (side i k above) P N)
    (hf : ((Layer.total f s).support : Set Site) ⊆ side i k above) :
    Local (side i k above) (outerTest ν z n f s P N) :=
  (test_local hf he.1 he.2).smul _

theorem form_gram (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (U V P N : Legs) :
    form ν i k (innerTest z n i k U V) (innerTest z n i k P N) =
      gram ν z n i k U V P N := by
  unfold innerTest
  rw [form_smul_left, form_smul_right, form_conj, form_mirror, form_symm hν,
    form_test, mirrorDose_zero, zero_add, gram, ← mul_assoc, ← pow_add]

theorem form_scaled (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (f : K → Dose) (s : Finset K) (U V P N : Legs) :
    form ν i k (innerTest z n i k U V) (outerTest ν z n f s P N) =
      scaled ν z n f s (U ++ P) (V ++ N) := by
  unfold innerTest outerTest
  rw [form_smul_left, form_smul_right]
  simp only [test_mirror, test_conj, mirrorDose_zero, form_test, mirrorLegs_mirrorLegs,
    zero_add, scaled, Layer.read, List.length_append, add_add_add_comm U.length P.length,
    pow_add]
  ring

theorem form_gram_sum (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (a : Finset J) (c : J → ℝ) (U V : J → Legs) :
    let H := fun w => ∑ j ∈ a, c j • innerTest z n i k (U j) (V j) w
    form ν i k H H = ∑ j ∈ a, ∑ l ∈ a, c j * c l * gram ν z n i k (U j) (V j) (U l) (V l) := by
  dsimp only
  rw [form_sum_smul_self ν i k a c _ (fun j _ => continuous_innerTest z n i k (U j) (V j))]
  simp only [form_gram hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
