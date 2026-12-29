module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.ReversalWick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Trial.Reflection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Word
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The conjugating Wightman moments determine an antiunitary on the original vacuum space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Reconstruction (timeMirror timeMirror_involutive)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped ComplexConjugate InnerProductSpace

abbrev ComplexWindow := SchwartzMap (Point 2) ℂ

def timeReflected (f : ComplexWindow) : ComplexWindow :=
  JointField.conjugate (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeMirror f)

theorem timeReflected_apply (f : ComplexWindow) (y : Point 2) :
    timeReflected f y = conj (f (timeMirror y)) := by rfl

private def reflectLetter (a : JointField.Letter 2 (Fin 2)) : JointField.Letter 2 (Fin 2) :=
  (a.1,timeReflected a.2)

private theorem reflectLetter_twice (a : JointField.Letter 2 (Fin 2)) :
    reflectLetter (reflectLetter a) = a := by
  refine Prod.ext rfl (SchwartzMap.ext fun y => ?_)
  change timeReflected (timeReflected a.2) y = _
  rw [timeReflected_apply,timeReflected_apply,timeMirror_involutive,starRingEnd_self_apply]

private theorem timeReflected_star (f : ComplexWindow) :
    timeReflected (JointField.conjugate f) = JointField.conjugate (timeReflected f) := by
  exact SchwartzMap.ext fun y => by
    rw [Critical.Vacuum.conjugate_apply,timeReflected_apply,timeReflected_apply]
    rfl

private theorem moment_time_reflect {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W)
    (w : Critical.Vacuum.Word 2 (Fin 2)) :
    Critical.Vacuum.moment W (w.map reflectLetter) = conj (Critical.Vacuum.moment W w) := by
  let l := Critical.Vacuum.labels w
  let f := Critical.Vacuum.tests w
  have hw : Critical.Vacuum.make l f = w := Critical.Vacuum.make_labels_tests w
  rw [← hw]
  have hr : (Critical.Vacuum.make l f).map reflectLetter =
      Critical.Vacuum.make l (fun i => timeReflected (f i)) := by
    rw [Critical.Vacuum.make,List.map_ofFn]
    rfl
  rw [hr,Critical.Vacuum.moment_make,Critical.Vacuum.moment_make,
    ← wightman_time_reflect hM l (SchwartzMap.productTensor f)]
  congr 1
  exact SchwartzMap.ext fun x => by
    simp only [SchwartzMap.productTensor_apply,Critical.Reconstruction.reflect_apply,timeReflected_apply,
      map_prod]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

private theorem word_gram (hr : J.IsRegular) (hw : J.Represents W)
    (had : ∀ i, J.adjoint i = i) (u v : Critical.Vacuum.Word 2 (Fin 2)) :
    ⟪J.vector u,J.vector v⟫_ℂ = Critical.Vacuum.moment W (Critical.Vacuum.reverseAdjoint u ++ v) := by
  have hv (w : Critical.Vacuum.Word 2 (Fin 2)) :
      ⟪J.vacuum.val,J.vector w⟫_ℂ = Critical.Vacuum.moment W w := by
    rw [← Critical.Vacuum.make_labels_tests w,Critical.Vacuum.moment_make]
    exact (hw _ _ _ _ (SchwartzMap.productTensor_apply _)).symm
  have h : J.starWord u = Critical.Vacuum.reverseAdjoint u := by
    simp [JointField.starWord,Critical.Vacuum.reverseAdjoint,Critical.Vacuum.adjointLetter,had]
  change ⟪(J.word u J.vacuum).val,(J.word v J.vacuum).val⟫_ℂ = _
  rw [Projection.adjoint_word hr,h,← hv]
  simp only [JointField.vector,JointField.word,List.map_append,List.prod_append,mul_apply_eq_comp]

theorem magnetic_time_reversal_words [CompleteSpace E]
    {Q : FieldLaw 2} {M : MomentFamily 2} (hM : Reconstructs Q M W)
    (hr : J.IsRegular) (hw : J.Represents W) (had : ∀ i, J.adjoint i = i) :
    ∃ θ : Conjugation E, ∀ w, θ.act (J.vector w) =
      J.vector (w.map fun a => (a.1,timeReflected a.2)) := by
  let X := Critical.Vacuum.Word 2 (Fin 2)
  have htw : reflectLetter ∘ reflectLetter = id := funext reflectLetter_twice
  have hpair (u v : X) :
      ⟪J.vector (u.map reflectLetter),J.vector (v.map reflectLetter)⟫_ℂ =
        conj ⟪J.vector u,J.vector v⟫_ℂ := by
    have hs : Critical.Vacuum.reverseAdjoint (u.map reflectLetter) =
        (Critical.Vacuum.reverseAdjoint u).map reflectLetter := by
      simp only [Critical.Vacuum.reverseAdjoint,← List.map_reverse,List.map_map,Function.comp_def,
        Critical.Vacuum.adjointLetter,reflectLetter,timeReflected_star]
    rw [word_gram hr hw had,word_gram hr hw had,hs,← List.map_append,moment_time_reflect hM]
  let L : (X →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ J.vector
  let P : (X →₀ ℂ) →ₗ⋆[ℂ] E :=
    { toFun := fun p => p.sum fun w z => conj z • J.vector (w.map reflectLetter)
      map_add' := fun p q => by rw [Finsupp.sum_add_index'] <;> simp [map_add,add_smul]
      map_smul' := fun c p => by
        rw [Finsupp.sum_smul_index]
        · simp only [Finsupp.smul_sum,map_mul,mul_smul]
        · simp }
  have hP (w : X) (z : ℂ) :
      P (.single w z) = conj z • J.vector (w.map reflectLetter) := by
    change (Finsupp.single w z).sum
      (fun v c => conj c • J.vector (v.map reflectLetter)) = _
    rw [Finsupp.sum_single_index (by simp)]
  have hinner (p q : X →₀ ℂ) : ⟪P p,P q⟫_ℂ = conj ⟪L p,L q⟫_ℂ := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p r hp hq => simp only [map_add,inner_add_left,hp,hq]
    | single u c =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hs => simp only [map_add,inner_add_right,hq,hs]
      | single v d =>
        simp only [hP,L,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,hpair,
          map_mul,starRingEnd_self_apply]
  have hnorm (p : X →₀ ℂ) : ‖P p‖ = ‖L p‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),hinner]
    rfl
  have hd : DenseRange L := by
    change Dense (Set.range L)
    rw [← LinearMap.coe_range,Finsupp.range_linearCombination]
    exact hr.cyclic
  let U := P.extendOfIsometry hd hnorm
  have hU (p : X →₀ ℂ) : U (L p) = P p := P.extendOfIsometry_eq hd hnorm p
  have hu (w : X) : U (J.vector w) = J.vector (w.map reflectLetter) := by
    simpa only [L,Finsupp.linearCombination_single,hP,map_one,one_smul] using hU (.single w 1)
  have huu (x : E) : U (U x) = x := by
    refine hd.induction ?_ (isClosed_eq (U.continuous.comp U.continuous) continuous_id) x
    rintro _ ⟨p,rfl⟩
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | single w c =>
      simp only [L,Finsupp.linearCombination_single,map_smulₛₗ,hu,List.map_map,htw,List.map_id,
        starRingEnd_self_apply]
  have hUinner (x y : E) : ⟪U x,U y⟫_ℂ = ⟪y,x⟫_ℂ := by
    refine hd.induction ?_
      (isClosed_eq (U.continuous.inner continuous_const) (continuous_const.inner continuous_id)) x
    rintro _ ⟨p,rfl⟩
    refine hd.induction ?_
      (isClosed_eq (continuous_const.inner U.continuous) (continuous_id.inner continuous_const)) y
    rintro _ ⟨q,rfl⟩
    rw [hU,hU,hinner,inner_conj_symm]
  let A : E ≃ₗᵢ⋆[ℂ] E :=
    { toLinearEquiv := { U.toLinearMap with invFun := U, left_inv := huu, right_inv := huu }
      norm_map' := U.norm_map }
  exact ⟨⟨A,huu,hUinner⟩,hu⟩

theorem magnetic_time_reversal [CompleteSpace E]
    {Q : FieldLaw 2} {M : MomentFamily 2} (hM : Reconstructs Q M W)
    (hr : J.IsRegular) (hw : J.Represents W) (had : ∀ i, J.adjoint i = i) :
    ∃ θ : Conjugation E, Projection.Reverses J θ ∧
      ∀ y ∈ Projection.trials J Projection.Inversion.region,
        θ.act y ∈ Projection.trials J Projection.Inversion.region := by
  obtain ⟨θ,hθ⟩ := magnetic_time_reversal_words hM hr hw had
  exact ⟨θ,Transfer.reverses_of_reflected_words timeReflected_apply hθ,
    Transfer.trial_reflection_of_words timeReflected_apply hθ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
