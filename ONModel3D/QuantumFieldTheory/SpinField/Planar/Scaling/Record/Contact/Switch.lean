module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Local

/-! Conditional on the two exposed prefixes, the middle bridge
pays for one absolute time mark. The entrance radii may be used
by the middle even if the two entrances coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal

variable {I E J : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype J]
  {D A : I → Prop} {Y : J → I} {γ K : ℝ≥0∞} {a b : I} (g : Bridge.Graph I E)

theorem cut_switch (h : Hitting g D A Y γ K) (hy : ∀ j, D (Y j))
    (ha : ¬ D a) (hb : ¬ D b) (p q : Prefix D) :
    γ * cutLaw g a b (gate A) 1 p q ≤
      K * ∑ j : J, cutLaw g a b 1 (spendAt (Y j)) p q := by
  let v := p.val.1 ++ q.val.1
  let R := middleLaw g p.val.2 q.val.2 (gate A) 1
  let T (j : J) := middleLaw g p.val.2 q.val.2 1 (spendAt (Y j))
  have hR : Measurable R := measurable_middle g _ _ _ measurable_const
  have hT (j : J) : Measurable (T j) := measurable_middle g _ _ _ (measurable_spend _)
  refine (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp ?_
  rw [mul_left_comm (Z g 1),mul_left_comm (Z g 1) K,Finset.mul_sum,
    disintegrate g a b _ (show Measurable (1 : Reading I) from measurable_const)]
  simp_rw [disintegrate g a b _ (measurable_spend _)]
  rw [← Finset.mul_sum,mul_left_comm γ,mul_left_comm K]
  by_cases hp : edge g a p = 0
  · simp [hp]
  by_cases hq : edge g b q = 0
  · simp [hq]
  apply mul_le_mul_right
  change γ * integrate v R 1 ≤ K * ∑ j : J, integrate v (T j) 1
  rw [← integrate_finset Finset.univ T hT,← integrate_smul _ hR,
    ← integrate_smul _ (Finset.measurable_sum _ (fun j _ => hT j))]
  refine integrate_prefix (D := D) _ ?_ (middle_replace g h hy _ _
    (rim_of_edge g ha hp) (rim_of_edge g hb hq))
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact p.property.2.1 _ hx
  exact q.property.2.1 _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
