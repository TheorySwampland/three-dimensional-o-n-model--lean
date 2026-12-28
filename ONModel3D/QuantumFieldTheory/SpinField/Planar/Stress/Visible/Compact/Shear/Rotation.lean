module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial

/-!
# Weak rotation action on a single radial stress

Rotate the magnetic word and undo that same rotation on the tensor
polarization. After differentiation the two matrix indices yield
the two terms of the infinitesimal tensor action.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M₁ : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {x : Config 2 n} {A : Tensor}

theorem rotate_pairing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (hc : Covariant K₀ Δ B) (hA : A.IsSymm) (l : Fin n → Fin 2) (hx : Good x)
    {Q : Tensor} (hQ : Q.transpose * Q = 1) :
    ⟪Shear.stressState (magneticExtension K₀) Δ B A,
      state (magneticExtension K₀) Δ l (Q.mulVec ∘ x)⟫ =
      ⟪Shear.stressState (magneticExtension K₀) Δ B (Q.transpose * A * Q),
        state (magneticExtension K₀) Δ l x⟫ := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hr : (Q.transpose * A * Q).IsSymm := by
    simpa only [Matrix.transpose_transpose] using polar_symmetric (Q := Q.transpose) hA
  have hi := hc.similar hr l (inverse_distinct hx) Q 0 1 hQ one_pos
  have he : Q * (Q.transpose * A * Q) * Q.transpose = A := by
    rw [← mul_assoc, ← mul_assoc, hQ', one_mul, mul_assoc, hQ', mul_one]
  have hv : inversion ∘ (Q.mulVec ∘ x) = fun k => Q.mulVec ((inversion ∘ x) k) :=
    funext fun k => inv_spatial hQ _
  simp only [he, Matrix.mulVec_zero, one_smul, add_zero, Real.one_rpow, one_mul] at hi
  rw [← hv, single_inverse hν hS h _ B l (hx.spatial hQ),
    single_inverse hν hS h _ B l hx] at hi
  have hs : size Δ (Q.mulVec ∘ x) = size Δ x := by
    simp only [size, Function.comp_apply, radius_mulVec hQ]
  rw [hs] at hi
  exact mul_left_cancel₀ (size_pos Δ hx).ne' hi

theorem action_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (B : ℝ) (a b i j : Fin 3) :
    stressLinear hν hS h B (part a b * Motion.J i j - Motion.J i j * part a b) =
      action (tensor K₀ Δ B) a b i j := by
  rw [commutator, action, map_add, map_sub, map_sub]
  have he (p : Prop) [Decidable p] (D : Tensor) :
      stressLinear hν hS h B (if p then D else 0) =
        if p then stressLinear hν hS h B D else 0 := by
    split <;> simp
  rw [he, he, he, he]
  rfl

theorem tensor_rotation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (hc : Covariant K₀ Δ B) (l : Fin n → Fin 2) (hx : Good x) (a b i j : Fin 3) :
    ⟪tensor K₀ Δ B a b, M (magneticExtension K₀) Δ l x i j⟫ =
      ⟪action (tensor K₀ Δ B) a b i j, state (magneticExtension K₀) Δ l x⟫ := by
  let G := magneticExtension K₀
  let f := fun t : ℝ => Motion.frame 1 (Motion.turn i j t) x
  let L := (stressLinear hν hS h B).toContinuousLinearMap
  have he : f 0 = x := by funext k; simp [f, Motion.frame]
  have hh : HasDerivAt (fun t => state G Δ l (f t)) (M G Δ l x i j) 0 :=
    (state_deriv (magneticExtension_conformal hν hS h) l hx).comp_hasDerivAt_of_eq 0
      (Motion.turn_deriv_frame i j x) he.symm
  have h₁ := (hasDerivAt_const (0:ℝ) (tensor K₀ Δ B a b)).inner ℝ hh
  have ht : HasDerivAt
      (fun t => L ((Motion.turn i j t).transpose * part a b * Motion.turn i j t))
      (L (part a b * Motion.J i j - Motion.J i j * part a b)) (0:ℝ) := by
    open scoped Matrix.Norms.Operator in
    exact L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (Motion.turn_deriv_polarization i j (part a b))
  have h₂ := ht.inner ℝ (hasDerivAt_const (0:ℝ) (state G Δ l x))
  rw [inner_zero_left, add_zero] at h₁
  rw [inner_zero_right, zero_add] at h₂
  rw [← action_eq hν hS h]
  refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t => ?_))
  have hu : f t = (Motion.turn i j t).mulVec ∘ x := by
    funext k
    simp [f, Motion.frame]
  simp only [hu]
  exact rotate_pairing hν hS h hc (part_symmetric a b) l hx (Motion.turn_orthogonal i j t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
