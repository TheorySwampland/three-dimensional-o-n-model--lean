module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered

/-! The second moment of any radial weight is diagonal with equal entries.
Coordinate reflections and permutations suffice, even with the total
Bochner integral convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

def moment2 (F : ℝ → ℝ) (a b : Fin 3) : ℝ := ∫ u : Point 2, F (radius u) * u a * u b

theorem moment2_diag (F : ℝ → ℝ) (a b : Fin 3) : moment2 F a a = moment2 F b b := by
  let e := Equiv.swap b a
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) e
  have hm : MeasurePreserving E := volume_measurePreserving_piCongrLeft _ _
  have he (u : Point 2) (j : Fin 3) : E u (e j) = u j :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) e u j
  have hr (u : Point 2) : radius (E u) = radius u := by
    unfold radius
    congr 1
    rw [← Equiv.sum_comp e (fun j => E u j ^ 2)]
    simp only [he]
  have ha (u : Point 2) : E u a = u b := by simpa [e] using he u b
  unfold moment2
  rw [← hm.integral_comp' (g := fun u : Point 2 => F (radius u) * u a * u a)]
  simp only [hr, ha]

theorem moment2_off (F : ℝ → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    moment2 F a b = 0 := by
  let e : Fin 3 → ℝ ≃ᵐ ℝ := fun i =>
    if i = a then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  let E : Point 2 ≃ᵐ Point 2 := MeasurableEquiv.piCongrRight e
  have hm (i : Fin 3) : MeasurePreserving (e i) := by
    unfold e
    split
    · exact Measure.measurePreserving_neg _
    exact MeasurePreserving.id _
  have hE : MeasurePreserving E :=
    volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
      (f := fun i => ⇑(e i)) hm
  have he (u : Point 2) (j : Fin 3) : E u j = if j = a then -u j else u j := by
    change e j (u j) = _
    unfold e
    split <;> rfl
  have hr (u : Point 2) : radius (E u) = radius u := by
    unfold radius
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
    rw [he]
    split <;> simp
  have hs : moment2 F a b = -moment2 F a b := by
    unfold moment2
    conv_lhs => rw [← hE.integral_comp' (g := fun u : Point 2 => F (radius u) * u a * u b)]
    simp only [hr, he, ite_true, ite_eq_right hab.symm, mul_neg, neg_mul, integral_neg]
  linarith only [hs]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
