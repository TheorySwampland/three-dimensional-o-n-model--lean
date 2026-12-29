module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Bound
import Mathlib.Tactic.Ring

/-! The independent sensor law factors on two disjoint supports
after the field is fixed. Integrating then gives their pairing under
the actual letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Reference MeasureTheory Meet.Reading
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {q : Letters A} {W : Reader A} {S T : Finset Site}

private theorem private_pair (W : Reader A) (ω : Field 2) (hs : Disjoint S T)
    (x : ↥S → A) (y : ↥T → A) :
    W.sensor.given ω (event S x ∩ event T y) =
      ENNReal.ofReal (probability W S x ω * probability W T y ω) := by
  let R := (↑S : Set Site)ᶜ
  let j : ↥T → ↥R := fun i => ⟨i.val,fun h => Finset.disjoint_left.mp hs h i.property⟩
  let B := {u : ↥R → A | u ∘ j = y}
  have hb : MeasurableSet B := (measurableSet_singleton y).preimage
    (show Measurable (fun u : ↥R → A => u ∘ j) from
      Measurable.of_eval fun i => measurable_pi_apply (j i))
  have he : event T y = outside S B := rfl
  rw [he,event,Sensor.given_inter W.sensor ω S x hb,← he,
    event,Sensor.given_cylinder,Sensor.given_cylinder,
    ENNReal.ofReal_mul (Image.weight_bounds W _ x ω).1]
  rfl

theorem separated_pair (h : W.sensor.draw Q = q) (hs : Disjoint S T)
    (x : ↥S → A) (y : ↥T → A) :
    ⟪(Hilbert.tests q).word S x,(Hilbert.tests q).word T y⟫ =
      ∫ ω, probability W S x ω * probability W T y ω ∂Q.toMeasure := by
  change ⟪mark q (measurable_event S x),mark q (measurable_event T y)⟫ = _
  rw [overlap,measureReal_def,← h,Sensor.draw_apply _ _
    ((measurable_event S x).inter (measurable_event T y))]
  simp_rw [private_pair W _ hs x y]
  exact (integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun ω => mul_nonneg (Image.weight_bounds W _ x ω).1
      (Image.weight_bounds W _ y ω).1)
    ((Image.weight_measurable W S x).mul (Image.weight_measurable W T y)).aestronglyMeasurable).symm

theorem separated_table (h : W.sensor.draw Q = q) (hs : Disjoint S T)
    (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ) :
    ⟪(Hilbert.tests q).expand S f,(Hilbert.tests q).expand T g⟫ =
      ∫ ω, (∑ x, f x * probability W S x ω) * (∑ y, g y * probability W T y ω) ∂Q.toMeasure := by
  have hi (x : ↥S → A) (y : ↥T → A) :
      Integrable (fun ω => f x * probability W S x ω * (g y * probability W T y ω)) Q.toMeasure := by
    have hu : Integrable (probability W T y) Q.toMeasure :=
      Integrable.of_bound (Image.weight_measurable W T y).aestronglyMeasurable 1
        (.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Image.weight_bounds W _ y ω).1]
          exact (Image.weight_bounds W _ y ω).2)
    simp only [mul_assoc]
    exact (Image.weighted_integrable (Image.weight_measurable W S x)
      (Image.weight_bounds W _ x) (hu.const_mul (g y))).const_mul (f x)
  simp only [Tests.expand,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ => hi x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun x _ => hi x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [separated_pair h hs]
  simp_rw [mul_assoc,mul_left_comm (probability W S x _) (g y)]
  rw [integral_const_mul,integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
