module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Reflect
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Newton
import NonzeroQFT.HankelMirrorVolume

/-! The reflection of smooth tests in the plane `x 0 = 0`. It commutes with the
gradient and the divergence, and preserves the square norm and the Newton pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open MeasureTheory QFTInfra.Foundation
open Joint (Compact Test compFlip compFlip_apply flip_some_apply cur cur_some cur_none grad div
  dot)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- The mirror image of a point. -/
def back : Point 2 ≃L[ℝ] Point 2 := (Normal.axis 0).mirror.reflect

/-- The sign of a direction under the reflection. -/
def turnSign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

theorem back_apply (y : Point 2) (i : Fin 3) : back y i = turnSign i * y i := by
  change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (y i) = _
  unfold turnSign
  split_ifs <;> simp

theorem back_zero (y : Point 2) : back y 0 = -y 0 := by simp [back_apply, turnSign]

theorem back_back (y : Point 2) : back (back y) = y := (Normal.axis 0).mirror.reflect_involutive y

theorem turnSign_sq (i : Fin 3) : turnSign i * turnSign i = 1 := by
  unfold turnSign
  split_ifs <;> norm_num

theorem back_single (i j : Fin 3) :
    back (Pi.single j 1) i = if i = j then turnSign i else 0 := by
  rw [back_apply, Pi.single_apply]
  split_ifs <;> simp

theorem measurePreserving_back : MeasurePreserving back (volume : Measure (Point 2)) volume :=
  (Normal.axis 0).mirror.measurePreserving_reflect

theorem integral_back (F : Point 2 → ℝ) : ∫ y, F (back y) = ∫ y, F y :=
  measurePreserving_back.integral_comp back.toHomeomorph.measurableEmbedding F

/-- The mirror image of a scalar test. -/
def mirrorTest : RealTest →L[ℝ] RealTest := compFlip (.axis 0)

theorem mirrorTest_apply (f : RealTest) (y : Point 2) : mirrorTest f y = f (back y) := rfl

theorem mirrorTest_mirrorTest (f : RealTest) : mirrorTest (mirrorTest f) = f := by
  ext y
  rw [mirrorTest_apply, mirrorTest_apply, back_back]

theorem compact_mirrorTest {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(mirrorTest f)) := hf.comp_homeomorph back.toHomeomorph

/-- The mirror image of a vector test. -/
def mirrorField (u : Fin 3 → RealTest) : Fin 3 → RealTest := fun i => turnSign i • mirrorTest (u i)

theorem flip_cur (u : Fin 3 → RealTest) : Joint.flip (.axis 0) (cur u) = cur (mirrorField u) := by
  funext a
  cases a with
  | none => exact map_zero mirrorTest
  | some i =>
    ext y
    rw [flip_some_apply]
    change ∑ j, back (Pi.single j 1) i * u j (back y) = turnSign i * u i (back y)
    simp [back_single]

theorem compact_mirrorField {u : Fin 3 → RealTest} (hu : Compact u) : Compact (mirrorField u) :=
  fun i => (compact_mirrorTest (hu i)).smul_left (f := fun _ => turnSign i)

theorem mirrorField_add (u v : Fin 3 → RealTest) :
    mirrorField (u + v) = mirrorField u + mirrorField v := by
  funext i
  simp [mirrorField]

theorem mirrorField_sub (u v : Fin 3 → RealTest) :
    mirrorField (u - v) = mirrorField u - mirrorField v := by
  funext i
  simp [mirrorField, smul_sub]

theorem mirrorField_mirrorField (u : Fin 3 → RealTest) : mirrorField (mirrorField u) = u := by
  funext i
  simp only [mirrorField, map_smul, mirrorTest_mirrorTest, smul_smul, turnSign_sq, one_smul]

theorem axisDerivative_mirrorTest (i : Fin 3) (f : RealTest) :
    axisDerivative i (mirrorTest f) = turnSign i • mirrorTest (axisDerivative i f) := by
  ext y
  change fderiv ℝ (fun z => f (back z)) y (Pi.single i 1) =
    turnSign i * fderiv ℝ f (back y) (Pi.single i 1)
  have h1 : HasFDerivAt (fun z => f (back z)) ((fderiv ℝ f (back y)).comp
      (back : Point 2 →L[ℝ] Point 2)) y :=
    ((f.smooth 1).differentiable one_ne_zero (back y)).hasFDerivAt.comp y back.hasFDerivAt
  have h2 : back (Pi.single i 1) = turnSign i • (Pi.single i 1 : Point 2) := by
    funext j
    rw [back_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · rw [h]
    · simp [Pi.single_eq_of_ne h]
  rw [h1.fderiv]
  change fderiv ℝ f (back y) (back (Pi.single i 1)) = _
  rw [h2, map_smul, smul_eq_mul]

theorem grad_mirrorTest (g : RealTest) : grad (mirrorTest g) = mirrorField (grad g) :=
  funext fun i => axisDerivative_mirrorTest i g

theorem div_mirrorField (u : Fin 3 → RealTest) : div (mirrorField u) = mirrorTest (div u) := by
  simp only [div, mirrorField, map_smul, map_sum, axisDerivative_mirrorTest, smul_smul, turnSign_sq,
    one_smul]

theorem dot_mirrorField (u v : Fin 3 → RealTest) : dot (mirrorField u) (mirrorField v) = dot u v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_back fun y => u i y * v i y]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change turnSign i * u i (back y) * (turnSign i * v i (back y)) = _
  linear_combination u i (back y) * v i (back y) * turnSign_sq i

theorem dot_mirrorField_left (u v : Fin 3 → RealTest) :
    dot (mirrorField u) v = dot u (mirrorField v) := by
  conv_lhs => rw [← mirrorField_mirrorField v]
  exact dot_mirrorField u (mirrorField v)

theorem newtonPair_mirrorTest (f g : RealTest) :
    newtonPair (mirrorTest f) (mirrorTest g) = newtonPair f g := by
  have h := (measurePreserving_back.prod measurePreserving_back).integral_comp
    (back.toHomeomorph.prodCongr back.toHomeomorph).measurableEmbedding
    fun p : Point 2 × Point 2 => f p.1 * g p.2 / (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2))
  refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) h
  have h1 (i : Fin 3) : (back p.1 i - back p.2 i) ^ 2 = (p.1 i - p.2 i) ^ 2 := by
    rw [back_apply, back_apply]
    linear_combination (p.1 i - p.2 i) ^ 2 * turnSign_sq i
  change _ = f (back p.1) * g (back p.2) / (4 * Real.pi * Real.sqrt (∑ i, (back p.1 i - back p.2 i) ^ 2))
  simp only [h1]
  rfl

theorem newtonPair_mirrorTest_left (f g : RealTest) :
    newtonPair (mirrorTest f) g = newtonPair f (mirrorTest g) := by
  conv_lhs => rw [← mirrorTest_mirrorTest g]
  exact newtonPair_mirrorTest f (mirrorTest g)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
