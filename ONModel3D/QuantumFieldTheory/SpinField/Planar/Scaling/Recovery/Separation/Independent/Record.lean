module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Law
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Equality of all real exponential readings identifies the whole
magnetic record through its finite dimensional marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info info_le record measurable_record evaluate)

variable {μ : FieldLaw 2} {U V W : Set (Point 2)} {X Y : Field 2 → ℝ}

variable {A B : Measure (Field 2)} [IsFiniteMeasure A] [IsFiniteMeasure B]

/-- A linear projection of the finite table is again one supported test. -/
theorem finite {I : Type} [Fintype I] (f : I → Window U)
    (h : ∀ g : Window U, A.map (fun ω => ω g.val) = B.map (fun ω => ω g.val)) :
    A.map (fun ω i => ω (f i).val) = B.map (fun ω i => ω (f i).val) := by
  classical
  let X (ω : Field 2) (i : I) := ω (f i).val
  have hx : Measurable X := Measurable.of_eval fun i => (continuous_eval_const _).measurable
  apply Measure.ext_of_charFunDual
  funext L
  let a (i : I) := L (Pi.single i 1)
  let v := ∑ i, a i • (f i).val
  have hs : HasCompactSupport ⇑v ∧ tsupport ⇑v ⊆ U := by
    let e := (Fintype.equivFin I).symm
    unfold v
    rw [← e.sum_comp (fun i => a i • (f i).val)]
    exact Scaling.Transformation.Vector.sum_supported (f := fun i => (f (e i)).val)
      (fun i => (f (e i)).property.1) (fun i => (f (e i)).property.2) (fun i => a (e i)) _
  have he : L ∘ X = fun ω : Field 2 => ω v := by
    funext ω
    unfold v
    rw [Function.comp_apply, ← L.sum_comp_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change L (Pi.single i (X ω i)) = ω (a i • (f i).val)
    have hi : Pi.single i (X ω i) = (X ω i) • (Pi.single i 1 : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hi, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  change charFunDual (A.map X) L = charFunDual (B.map X) L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hx, Measure.map_map L.continuous.measurable hx,
    he]
  exact congrArg (fun M => charFun M 1) (h ⟨v,hs⟩)

theorem record_eq
    (hi : ∀ g : Window U, Integrable (fun ω : Field 2 => Real.exp (ω g.val)) A)
    (he : ∀ g : Window U,
      (∫ ω, Real.exp (ω g.val) ∂A) = ∫ ω, Real.exp (ω g.val) ∂B) :
    A.map (record U) = B.map (record U) := by
  let P (S : Finset (Window U)) := (B.map (record U)).map (S.restrict (π := fun _ => ℝ))
  have h : IsProjectiveLimit (α := fun _ : Window U => ℝ) (B.map (record U)) P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ h
  intro S
  have hm := S.measurable_restrict (X := fun _ => ℝ)
  unfold P
  rw [Measure.map_map hm (measurable_record U), Measure.map_map hm (measurable_record U)]
  exact finite (fun i : ↥S => i.val) (scalar hi he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent
end
