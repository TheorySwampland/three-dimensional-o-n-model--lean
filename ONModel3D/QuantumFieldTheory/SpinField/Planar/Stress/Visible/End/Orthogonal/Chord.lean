module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Antipodal

/-! Reading the orthogonal tensor on a magnetic diameter. The
reciprocal magnification and the Kelvin factors leave exactly the
radial power of the two magnetic legs minus three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian QFTInfra.Field.CorrelationFunction
open Fixed Stress.Geometry Stress.Visible.Spin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B t : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}
    {W J : Family (Primary G Δ 3)} {v : Space G Δ}

open Multiple.Expansion (outerState)

theorem evaluate_face (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (ht : 0 < t) (ht' : t < 1)
    (s : Bool) (i : Fin 2) :
    evaluate G Δ ![i,i] 0 ![unitDiagonal s, -unitDiagonal s] v =
      t ^ (2*Δ-3) * ⟪v,vector G Δ (face ht ht' (2,s,i))⟫_ℝ := by
  let a := face ht ht' (2,s,i)
  let y := ![unitDiagonal s, -unitDiagonal s]
  have hm : magnify t⁻¹ (0,y) = a.outer := by
    refine Eq.trans ?_ (face_outer ht ht' (2,s,i)).symm
    funext j
    fin_cases j <;> simp [y, magnify, dir, faceDirection_two, smul_neg]
  have hi : Function.Injective (Fin.cons (0:Point 2) y) :=
    injective_three (Shear.unit_ne_zero s).symm (neg_ne_zero.mpr (Shear.unit_ne_zero s)).symm
      (Shear.unit_opposite s)
  have hd : ∀ j, 1 < radius (magnify t⁻¹ (0,y) j) := by
    rw [hm]
    exact a.outside
  have hz : inversion ∘ a.outer = a.point := funext fun k => inv_twice (a.point k)
  have hw : (∏ k, radius (inversion (a.outer k)) ^ (2*Δ)) = a.scale Δ := by
    change size Δ (inversion ∘ a.outer) = _
    rw [hz]
    rfl
  have hp : t⁻¹ ^ (((2 : ℕ):ℝ)*Δ+3) * a.scale Δ = t ^ (2*Δ-3) := by
    rw [show a = face ht ht' (2,s,i) from rfl, face_scale,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [evaluate_eq hc hb hv _ hi (inv_pos.mpr ht) hd,
    Multiple.Expansion.measure, innerSL_apply_apply, real_inner_smul_left,
    outerState, real_inner_smul_left, real_inner_comm]
  erw [hm, hw, hz, ← mul_assoc, hp, vector_eq_state]
  rfl

theorem Neutral.two (hv : Neutral v) {u : Config 2 2} (hu : Good u) (i j : Fin 2) :
    ⟪v,state G Δ ![i,j] u⟫_ℝ =
      if i = j then ⟪v,state G Δ ![0,0] u⟫_ℝ else 0 := by
  by_cases hij : i = j
  · subst j
    have he : Equiv.swap i (0:Fin 2) ∘ ![i,i] = ![0,0] := by
      funext k
      fin_cases k <;> simp
    have h := (hv ![i,i]).2.1 (Equiv.swap i 0) u hu (by rw [one_smul]; exact hu)
    rw [he, one_smul, one_mul] at h
    simpa only [ite_true] using h
  · have hbal : ¬Balanced ![i,j] := by
      intro h
      have h' := h i
      norm_num [Fin.prod_univ_two, Ne.symm hij] at h'
    rw [ite_eq_right hij, (hv ![i,j]).1 hbal u hu (by rw [one_smul]; exact hu), zero_mul]

theorem Neutral.evaluate_two (hv : Neutral v) (i j : Fin 2) (s : Bool) :
    evaluate G Δ ![i,j] 0 ![unitDiagonal s,-unitDiagonal s] v =
      if i = j then evaluate G Δ ![0,0] 0 ![unitDiagonal s,-unitDiagonal s] v else 0 := by
  let y := ![unitDiagonal s,-unitDiagonal s]
  have hi : Function.Injective (Fin.cons (0:Point 2) y) :=
    injective_three (Shear.unit_ne_zero s).symm (neg_ne_zero.mpr (Shear.unit_ne_zero s)).symm
      (Shear.unit_opposite s)
  let q := (has_scale hi).choose
  have hq : 0 < q := (has_scale hi).choose_spec.1
  have hd : ∀ k, 1 < radius (magnify q (0,y) k) := (has_scale hi).choose_spec.2
  have hz : Good (inversion ∘ magnify q (0,y)) :=
    (external ![i,j] (magnify_injective (p := (0,y)) hq (Fin.cons_injective_iff.mp hi).2) hd).good
  rw [evaluate, evaluate, dite_eq_left hi, dite_eq_left hi]
  simp only [Multiple.Expansion.measure, innerSL_apply_apply, outerState,
    real_inner_comm v, real_inner_smul_right]
  rw [hv.two hz i j]
  split
  · rfl
  · rw [mul_zero, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
