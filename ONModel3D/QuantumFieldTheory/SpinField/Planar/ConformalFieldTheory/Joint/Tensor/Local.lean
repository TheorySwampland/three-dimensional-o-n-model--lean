module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Locality and symmetry of the calibrated tensor

The matrix depends on finitely many spins and is invariant under internal
rotations and reflections. An integral orthogonal matrix is a signed
permutation, and the two cubic components transform separately. The
mean vanishes because the only invariant symmetric matrix is a multiple
of the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor direction)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Splitting (symmetricPart symmetricPart_symm)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem unit_row (v : Fin 3 → ℤ) (h : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1) :
    ∃ (k : Fin 3) (b : Bool), ∀ j, v j = if k = j then direction b else 0 := by
  have h0 : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by
    have h₁ : v 0 ≤ 1 := by
      nlinarith only [h, mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 0 - 2)]
    have h₂ : -1 ≤ v 0 := by
      nlinarith only [h, mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 0 + 2)]
    omega
  have h1 : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := by
    have h₁ : v 1 ≤ 1 := by
      nlinarith only [h, mul_self_nonneg (v 0), mul_self_nonneg (v 2), mul_self_nonneg (v 1 - 2)]
    have h₂ : -1 ≤ v 1 := by
      nlinarith only [h, mul_self_nonneg (v 0), mul_self_nonneg (v 2), mul_self_nonneg (v 1 + 2)]
    omega
  have h2 : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by
    have h₁ : v 2 ≤ 1 := by
      nlinarith only [h, mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2 - 2)]
    have h₂ : -1 ≤ v 2 := by
      nlinarith only [h, mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2 + 2)]
    omega
  have hc : (v 1 = 0 ∧ v 2 = 0 ∧ (v 0 = 1 ∨ v 0 = -1)) ∨
      (v 0 = 0 ∧ v 2 = 0 ∧ (v 1 = 1 ∨ v 1 = -1)) ∨
      (v 0 = 0 ∧ v 1 = 0 ∧ (v 2 = 1 ∨ v 2 = -1)) := by
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at h ⊢ <;> omega
  have hd : direction true = 1 ∧ direction false = -1 := ⟨rfl, rfl⟩
  rcases hc with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩
  · exact ⟨0, true, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩
  · exact ⟨0, false, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩
  · exact ⟨1, true, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩
  · exact ⟨1, false, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩
  · exact ⟨2, true, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩
  · exact ⟨2, false, fun j => by fin_cases j <;> simp [ha, hb, hc, hd]⟩

/-- An integral orthogonal matrix permutes the axes and changes signs. -/
theorem exists_signed (P : Matrix (Fin 3) (Fin 3) ℤ) (h : P * P.transpose = 1) :
    ∃ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool), ∀ i j,
      P i j = if π i = j then direction (s i) else 0 := by
  have hr (i : Fin 3) : P i 0 * P i 0 + P i 1 * P i 1 + P i 2 * P i 2 = 1 := by
    have := congrFun (congrFun h i) i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] using this
  choose p s hp using fun i => unit_row (P i) (hr i)
  have hi : Function.Injective p := by
    intro i j e
    by_contra hne
    have ho := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hp, Matrix.one_apply_ne hne, e,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at ho
    cases hs : s i <;> cases ht : s j <;> simp [hs, ht, direction] at ho
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), s, hp⟩

variable (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (u : Part → ℝ)

/-- Each entry is a combination of two scalar templates. -/
theorem localTensor_apply (σ : SpinConfiguration 2) (i j : Fin 3) :
    localTensor Δ B z D u σ i j =
      (-(u .diagonal)⁻¹) * template Δ B z (D.base .diagonal)
        (Stress.Fixed.component (symmetricPart (Matrix.single i j 1)) .diagonal) σ +
      (-(u .shear)⁻¹) * template Δ B z (D.base .shear)
        (Stress.Fixed.component (symmetricPart (Matrix.single i j 1)) .shear) σ := by
  have hs := symmetricPart_symm (Matrix.single i j (1 : ℝ))
  have h := contraction_symmetricPart (Matrix.single i j 1) _ (localTensor_symm Δ B z D u σ)
  rw [contraction_single] at h
  rw [← h, localTensor, contraction_combination, contraction_component, contraction_component,
    template_eq_contraction Δ B z _ _ (component_symm hs .diagonal),
    template_eq_contraction Δ B z _ _ (component_symm hs .shear)]

theorem localTensor_continuous (i j : Fin 3) :
    Continuous (fun σ => localTensor Δ B z D u σ i j) := by
  simp only [localTensor_apply]
  exact (continuous_const.mul (template_continuous _ _ _ _ _)).add
    (continuous_const.mul (template_continuous _ _ _ _ _))

theorem localTensor_bounded (i j : Fin 3) :
    IsBoundedObservable (fun σ => localTensor Δ B z D u σ i j) :=
  .of_continuous (localTensor_continuous Δ B z D u i j)

/-- The two parts are covariant with their own constants. -/
theorem localTensor_cubic : CubicTensor (localTensor Δ B z D u) := by
  intro σ π s i j
  have h (R : ℕ+) := templateTensor_cubic Δ B z R σ π s
  by_cases hij : i = j
  · subst j
    simp only [localTensor, Stress.Fixed.component, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Matrix.diag_apply, smul_eq_mul, h]
    ring
  · simp only [localTensor, Stress.Fixed.component, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (π.symm.injective.ne hij),
      smul_eq_mul, h]
    ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A cubic state has no mean stress. -/
theorem localTensor_mean (hν : IsFreeBoundaryState betaChi ν) (i j : Fin 3) :
    (∫ σ, localTensor Δ B z D u σ i j ∂ν.toMeasure) = 0 := by
  let E (i j : Fin 3) := ∫ σ, localTensor Δ B z D u σ i j ∂ν.toMeasure
  have he (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i j : Fin 3) :
      E i j = (direction (s (π.symm i)) : ℝ) * (direction (s (π.symm j)) : ℝ) *
        E (π.symm i) (π.symm j) := by
    have hp := (Threshold.reflected hν).1.cubic π (direction ∘ s)
      (fun i => by cases h : s i <;> simp [direction, h])
    calc
      E i j = ∫ σ, localTensor Δ B z D u σ i j ∂(ν.toMeasure.map
          fun σ => σ ∘ signedPermutation π (direction ∘ s)) :=
        (congrArg (fun m => ∫ σ, localTensor Δ B z D u σ i j ∂m) hp.map_eq).symm
      _ = ∫ σ, localTensor Δ B z D u (σ ∘ signedPermutation π (direction ∘ s)) i j
          ∂ν.toMeasure :=
        integral_map hp.measurable.aemeasurable
          (localTensor_bounded Δ B z D u i j).1.aestronglyMeasurable
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun σ => localTensor_cubic Δ B z D u σ π s i j)
  have hoff (h : i ≠ j) : E i j = 0 := by
    have hs := he (Equiv.refl _) (fun k => decide (k ≠ i)) i j
    simp [direction, h.symm] at hs
    linarith only [hs]
  have hdiag (k : Fin 3) : E k k = E 0 0 := by
    have hs := he (Equiv.swap k 0) (fun _ => true) k k
    simpa [direction] using hs
  have ht : E 0 0 + E 1 1 + E 2 2 = 0 := by
    have hb (k : Fin 3) := (localTensor_bounded Δ B z D u k k).integrable ν
    have hs : (∫ σ, (localTensor Δ B z D u σ 0 0 + localTensor Δ B z D u σ 1 1) +
        localTensor Δ B z D u σ 2 2 ∂ν.toMeasure) = 0 := by
      refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (integral_zero _ _)
      have hz := localTensor_trace Δ B z D u σ
      rwa [Matrix.trace_fin_three] at hz
    have h₁ := integral_add ((hb 0).add (hb 1)) (hb 2)
    have h₂ := integral_add (hb 0) (hb 1)
    simp only [Pi.add_apply] at h₁
    rw [h₁, h₂] at hs
    exact hs
  by_cases h : i = j
  · subst j
    change E i i = 0
    rw [hdiag 1, hdiag 2] at ht
    rw [hdiag i]
    linarith only [ht]
  · exact hoff h

/-- The calibrated six-pair matrix is a local tensor for every choice of
base widths and constants. -/
theorem isLocalTensor (hν : IsFreeBoundaryState betaChi ν) :
    IsLocalTensor ν (localTensor Δ B z D u) where
  support := by
    refine ⟨max (D.base .diagonal).val (D.base .shear).val, fun σ τ h => ?_⟩
    ext i j
    rw [localTensor_apply, localTensor_apply,
      dependsOn_box_mono (le_max_left _ _) (template_dependsOn Δ B z _ _) h,
      dependsOn_box_mono (le_max_right _ _) (template_dependsOn Δ B z _ _) h]
  measurable i j := (localTensor_bounded Δ B z D u i j).1
  bounded := by
    choose C hC using fun i j => (localTensor_bounded Δ B z D u i j).2
    refine ⟨∑ i, ∑ j, |C i j|, fun σ i j => (hC i j σ).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  centered := localTensor_mean Δ B z D u hν
  symmetric := localTensor_symm Δ B z D u
  traceless := localTensor_trace Δ B z D u
  internal R σ τ h := by
    ext i j
    rw [localTensor_apply, localTensor_apply, template_orthogonal Δ B z _ _ R σ τ h,
      template_orthogonal Δ B z _ _ R σ τ h]
  cubic := by
    intro Q hQ σ R
    obtain ⟨π, s, h⟩ := exists_signed Q.transpose (by rwa [Matrix.transpose_transpose])
    have hm : Q.transpose.mulVec = signedPermutation π (direction ∘ s) := by
      funext x i
      simp only [Matrix.mulVec, dotProduct, h, signedPermutation, Function.comp_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hr : R.transpose = cubeMatrix π s := by
      ext i j
      change ((Q.transpose i j : ℤ) : ℝ) = _
      rw [h, cubeMatrix, Matrix.of_apply]
      split <;> simp
    have hr' : R = (cubeMatrix π s).transpose := by rw [← hr, Matrix.transpose_transpose]
    ext i j
    rw [hm, localTensor_cubic, hr', Matrix.transpose_transpose, cubeMatrix_pullback]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
