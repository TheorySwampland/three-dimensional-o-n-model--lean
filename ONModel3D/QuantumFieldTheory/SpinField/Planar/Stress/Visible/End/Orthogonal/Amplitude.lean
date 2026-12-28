module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Orthogonal.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Amplitude

/-! Color neutrality forces a single diagonal coefficient in the
three-point function of the active tensor. Testing that coefficient
against the signed shear gives a scalar independent of the packet
width. -/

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

theorem shear_vector (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hJ : Covariant (angles hc hb 3) J) :
    polarize (values J) (polarization .shear) = (J 0 1).val := by
  have he : polarization .shear = (1/2 : ℝ) •
      (Matrix.single 0 1 1 + (Matrix.single 0 1 (1:ℝ) : Tensor).transpose) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [polarization, Matrix.single_apply]
  rw [he, (polarize_linear _).map_smul, (polarize_linear _).map_add,
    polarize_symm (values_symmetric hc hb hJ), polarize_single]
  change (1/2 : ℝ) • ((J 0 1).val + (J 0 1).val) = _
  module

theorem shear_reading (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hJ : Covariant (angles hc hb 3) J)
    (hp : (active G Δ (values J)).IsPrimary (fun _ => Δ))
    (hg : IsPolarized (active G Δ (values J))) (s : Bool) (i j : Fin 2) :
    evaluate G Δ ![i,j] 0 ![unitDiagonal s,-unitDiagonal s] (J 0 1).val =
      polarizedAmplitude Δ hg i j * 2 ^ (3 - 2 * Δ) * ((direction s : ℝ) / 2) := by
  rw [← WardFlux.Single.polarized_reading hp hg s i j, ← shear_vector hc hb hJ,
    ← active_cons]
  have he : Sum.inl (β := Tensor) ∘ ![i,j] = ![.inl i, .inl j] := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  rfl

theorem shear_colors (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hJ : Covariant (angles hc hb 3) J) (hn : Neutral (J 0 1).val)
    (hp : (active G Δ (values J)).IsPrimary (fun _ => Δ))
    (hg : IsPolarized (active G Δ (values J))) (i j : Fin 2) :
    polarizedAmplitude Δ hg i j = if i = j then polarizedAmplitude Δ hg 0 0 else 0 := by
  have he := hn.evaluate_two i j true
  rw [shear_reading hc hb hJ hp hg, shear_reading hc hb hJ hp hg] at he
  apply mul_right_cancel₀ (show (2:ℝ) ^ (3-2*Δ) ≠ 0 by positivity)
  apply mul_right_cancel₀ (show (direction true : ℝ) / 2 ≠ 0 by norm_num [direction])
  rw [he]
  split <;> simp

private theorem shear_weights (s : Bool) :
    weight (polarization .shear) 0 s = 0 ∧
    weight (polarization .shear) 1 s = 0 ∧
    weight (polarization .shear) 2 s = (direction s : ℝ) / 2 := by
  simp [weight, axes, polarization, Matrix.trace, Fin.sum_univ_three]
  ring

private theorem shear_face (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hJ : Covariant (angles hc hb 3) J) (hn : Neutral (J 0 1).val)
    (hp : (active G Δ (values J)).IsPrimary (fun _ => Δ))
    (hg : IsPolarized (active G Δ (values J))) (B : ℝ)
    (ht : 0 < t) (ht' : t < 1) (s : Bool) (i : Fin 2) :
    coefficient Δ B t (polarization .shear) (2,s,i) *
      ⟪(J 0 1).val,vector G Δ (face ht ht' (2,s,i))⟫_ℝ =
      amplitude Δ B 1 * (polarizedAmplitude Δ hg 0 0 * 2 ^ (3-2*Δ)) / 4 := by
  have ha := amplitude_mul Δ B ht (one_pos : (0:ℝ)<1)
  rw [mul_one] at ha
  have he := evaluate_face hc hb (J 0 1).property.1 ht ht' s i
  rw [shear_reading hc hb hJ hp hg, shear_colors hc hb hJ hn hp hg i i, ite_eq_left rfl] at he
  change amplitude Δ B t * weight (polarization .shear) 2 s * _ = _
  rw [(shear_weights s).2.2, ha]
  calc
    _ = amplitude Δ B 1 * ((direction s : ℝ) / 2) *
        (t ^ (2*Δ-3) * ⟪(J 0 1).val,vector G Δ (face ht ht' (2,s,i))⟫_ℝ) := by ring
    _ = _ := by
      rw [← he]
      cases s <;> norm_num [direction] <;> ring

theorem shear_packet (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hJ : Covariant (angles hc hb 3) J) (hn : Neutral (J 0 1).val)
    (hp : (active G Δ (values J)).IsPrimary (fun _ => Δ))
    (hg : IsPolarized (active G Δ (values J))) (B : ℝ)
    (ht : 0 < t) (ht' : t < 1) :
    ⟪(J 0 1).val,Shear.splitState G Δ B t (polarization .shear)⟫_ℝ =
      amplitude Δ B 1 * (polarizedAmplitude Δ hg 0 0 * 2 ^ (3-2*Δ)) := by
  have h₀ (s : Bool) (i : Fin 2) : coefficient Δ B t (polarization .shear) (0,s,i) = 0 := by
    change amplitude Δ B t * weight (polarization .shear) 0 s = _
    rw [(shear_weights s).1, mul_zero]
  have h₁ (s : Bool) (i : Fin 2) : coefficient Δ B t (polarization .shear) (1,s,i) = 0 := by
    change amplitude Δ B t * weight (polarization .shear) 1 s = _
    rw [(shear_weights s).2.1, mul_zero]
  have h₂ := shear_face hc hb hJ hn hp hg B ht ht'
  rw [Shear.splitState, dite_eq_left (And.intro ht ht'), combine, inner_sum]
  simp only [real_inner_smul_right, Fintype.sum_prod_type, Fin.sum_univ_three,
    h₀, h₁, h₂, zero_mul, Fintype.sum_bool, Fin.sum_univ_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
