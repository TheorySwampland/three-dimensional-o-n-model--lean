module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Bound

/-! From an error in the finite affine identity to a signed inequality
on the distant wall. The inserted label is the only position without
a counterpart in the smaller table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix

variable {I K : Type} [Fintype I] [Fintype K] {x : I → Point 2} {y : K → Point 2}
    {ν : Grid.Law} {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Label → Fin 2 → Observable} {W : K → Label → Fin 2 → Observable}
    {r : ℕ} {X : Observable} {E : ℝ}

theorem position_change_bound (e : Option K ≃ I) (J : Jet) (hν : IsFreeBoundaryState betaChi ν)
    (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure)
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ -
      (positionAverage x ν S V J σ - positionAverage y ν T W J σ)| ∂ν.toMeasure) ≤ E)
    {d : Option K → Label → ℝ}
    (hd : ∀ j b, wallReading ν (scoreChange e ν S V T W j b) r ≤ d j b) :
    wallReading ν X r ≤ E +
      ∑ j, ∑ b, |value (globalProbe (x (e j)) b) (J (x (e j)))| * d j b := by
  have ho := positionAverage_change_ae e J hy hS hV hT hW hi hj
  let a (z : Option K × Label) := value (globalProbe (x (e z.1)) z.2) (J (x (e z.1)))
  let F (z : Option K × Label) := scoreChange e ν S V T W z.1 z.2
  have hcost : (∫ σ, |X σ - (∑ z, a z • F z) σ| ∂ν.toMeasure) ≤ E := by
    refine le_trans (integral_congr_ae ?_).le he
    rw [Fintype.sum_prod_type]
    filter_upwards [ho] with σ hσ
    exact congrArg (fun t => |X σ - t|) hσ.symm
  have hc := (preservesWall_state hν r).weighted (F := F)
    (a := a) (e := fun z => d z.1 z.2) (L := Finset.univ) hX
    (fun z _ => scoreChange_integrable e hS hV hT hW hi hj z.1 z.2)
    (fun z _ => hd z.1 z.2) hcost
  rw [Fintype.sum_prod_type] at hc
  exact hc

theorem value_affine (A : Tensor) (x : Point 2) (b : Label) :
    value (globalProbe x b) (affineJet A x) = (probe b).1 ⬝ᵥ (A *ᵥ x) := by
  simp [value, globalProbe, affineJet, translation]

theorem sum_affine (A : Tensor) (x : Point 2) (d : Label → ℝ) :
    (∑ b : Label, |value (globalProbe x b) (affineJet A x)| * d b) =
      ∑ i : Fin 3, |(A *ᵥ x) i| * d (0, i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [value_affine, probe]

/-- With the origin at the inserted position, its own score does not
contribute. Only translational derivatives at the old labels remain. -/
theorem position_change_centered (e : Option K ≃ I) (A : Tensor)
    (hν : IsFreeBoundaryState betaChi ν) (hz : x (e none) = 0)
    (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure)
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ -
      (positionAverage x ν S V (affineJet A) σ - positionAverage y ν T W (affineJet A) σ)| ∂ν.toMeasure) ≤ E)
    {d : K → Fin 3 → ℝ}
    (hd : ∀ j b, wallReading ν (scoreChange e ν S V T W (some j) (0,b)) r ≤ d j b) :
    wallReading ν X r ≤ E + ∑ j, ∑ b, |(A *ᵥ y j) b| * d j b := by
  let D := fun i b => wallReading ν (scoreChange e ν S V T W i b) r
  have hh := position_change_bound e (affineJet A) hν hy hS hV hT hW hi hj hX he
    (d := D) (fun _ _ => le_rfl)
  simp only [sum_affine, Fintype.sum_option, hz, mulVec_zero, Pi.zero_apply, abs_zero,
    zero_mul, Finset.sum_const_zero, zero_add] at hh
  refine hh.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun b _ => ?_))
  rw [hy]
  exact mul_le_mul_of_nonneg_left (hd j b) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table
end
