module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

/-! The Lorentz pullback of a local letter is a compact Schwartz test.
Weak locality suffices to transport the exponential even when the
pullback does not preserve the chosen Gevrey class. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Equator.Projection (field Inside Pulses)
open Equator.Projection.Entire (Letter System letter vector word)
open Equator.Projection.Gevrey (windows tests)
open Transfer (lorentz lorentz_word lorentzFrame lorentzTest lorentzTest_inside mapTests)
open UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) (S : System J (windows (5/4)))

private theorem lorentz_algebra_le (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (D : Set (Point 2)) (ho : IsOpen D) :
    conjugate (lorentz hr had hw hW L hL) (S.algebra D) ≤
      S.algebra (lorentzFrame L hL '' D) := by
  let U := lorentz hr had hw hW L hL
  let F := lorentzFrame L hL
  let M := S.algebra (F '' D)
  have hOpen : IsOpen (F '' D) := F.toHomeomorph.isOpen_image.mpr ho
  have hP : Pulses J M (F '' D) := S.pulses (tests (by norm_num) hOpen)
  apply conjugate_le.mpr
  apply (MagneticNet.algebra_le S).mpr
  intro p hp t
  apply pulse_mem_of_weak_words S p _ t
  intro B hB u v
  rw [conjugate_commutant,mem_conjugate] at hB
  let B' := (U⁻¹).conjStarAlgEquiv.symm B
  have hB' : B' ∈ M.commutant := hB
  have hBact (x : E) : U (B x) = B' (U x) := by
    have he : (U⁻¹).conjStarAlgEquiv B' = B :=
      (U⁻¹).conjStarAlgEquiv.apply_symm_apply B
    have hx := congrArg (fun C : E →L[ℂ] E => C x) he
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] at hx
    apply U.symm.injective
    exact (U.symm_apply_apply _).trans hx.symm
  let f := lorentzTest L hL p.2.val
  let s (w : List (Letter (windows (5/4)))) : J.domain :=
    J.word (mapTests (lorentzTest L hL) (word w)) J.vacuum
  have hs (w : List (Letter (windows (5/4)))) : U (vector J w) = (s w).val :=
    lorentz_word hr had hw hW L hL (word w)
  have hfield (w : List (Letter (windows (5/4)))) :
      U (vector J (p :: w)) = (field J p.1 f (s w)).val := by
    rw [hs]
    have hc : lorentzTest L hL (JointField.complexify p.2.val) = JointField.complexify f :=
      SchwartzMap.ext (fun _ => by simp only [f,Transfer.lorentzTest_apply,JointField.complexify,
        SchwartzMap.postcompCLM_apply])
    have he : mapTests (lorentzTest L hL) (word (p :: w)) =
        (p.1,JointField.complexify f) :: mapTests (lorentzTest L hL) (word w) := by
      simp only [mapTests,Equator.Projection.Entire.word,List.map_cons,letter,hc]
    unfold s
    rw [he]
    rfl
  have hweak := hP.weak p.1 (lorentzTest_inside hL hp)
  calc
    ⟪B (vector J u),vector J (p :: v)⟫_ℂ =
        ⟪U (B (vector J u)),U (vector J (p :: v))⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪U (B (vector J (p :: u))),U (vector J v)⟫_ℂ := by
      rw [hBact (vector J u),hBact (vector J (p :: u)),hfield v,hfield u,hs u,hs v]
      exact hweak B' hB' (s u) (s v)
    _ = ⟪B (vector J (p :: u)),vector J v⟫_ℂ := U.inner_map_map _ _

/-- The magnetic algebras in the original spacetime test coordinates are Lorentz covariant. -/
theorem lorentz_algebra (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (D : Set (Point 2)) (ho : IsOpen D) :
    conjugate (lorentz hr had hw hW L hL) (S.algebra D) =
      S.algebra (lorentzFrame L hL '' D) := by
  let U := lorentz hr had hw hW L hL
  let F := lorentzFrame L hL
  let hL' := Transfer.proper_adjoint hL
  let U' := lorentz hr had hw hW (metricAdjoint L) hL'
  let F' := lorentzFrame (metricAdjoint L) hL'
  have hU : U' = U⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc
      U' * U = lorentz hr had hw hW (metricAdjoint L * L) (Transfer.proper_mul hL' hL) :=
        (Transfer.lorentz_mul hr had hw hW hL' hL).symm
      _ = 1 := by
        let action (A : {A : Matrix (Fin 3) (Fin 3) ℝ // IsProperOrthochronous A}) :=
          lorentz hr had hw hW A.val A.property
        have he : (⟨metricAdjoint L * L,Transfer.proper_mul hL' hL⟩ :
            {A : Matrix (Fin 3) (Fin 3) ℝ // IsProperOrthochronous A}) = ⟨1,Transfer.proper_one⟩ :=
          Subtype.ext (Transfer.adjoint_mul_left hL)
        exact (congrArg action he).trans (Transfer.lorentz_one hr had hw hW)
  have hF : Function.LeftInverse F' F := by
    intro x
    change lorentzFrame (metricAdjoint L) hL' (F x) = x
    rw [Transfer.lorentzFrame_apply,← Transfer.lorentzFrame_symm_apply L hL]
    exact F.symm_apply_apply x
  apply le_antisymm (lorentz_algebra_le hr had hw hW S L hL D ho)
  have hback := lorentz_algebra_le hr had hw hW S (metricAdjoint L) hL' (F '' D)
    (F.toHomeomorph.isOpen_image.mpr ho)
  change conjugate U' (S.algebra (F '' D)) ≤ S.algebra (F' '' (F '' D)) at hback
  rw [hU,hF.image_image] at hback
  simpa only [inv_inv] using conjugate_le.mp hback

/-- The geometric Lorentz transform of an open region carries its magnetic von Neumann algebra. -/
theorem lorentz_image (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) (O : Set Point) (ho : IsOpen O) :
    conjugate (lorentz hr had hw hW L hL) ((MagneticNet.net S).alg O) =
      (MagneticNet.net S).alg (wedgeCoordinates '' (lorentzFrame L hL '' (wedgeCoordinates ⁻¹' O))) := by
  change conjugate (lorentz hr had hw hW L hL) (S.algebra (wedgeCoordinates ⁻¹' O)) =
    S.algebra (wedgeCoordinates ⁻¹' (wedgeCoordinates '' (lorentzFrame L hL '' (wedgeCoordinates ⁻¹' O))))
  rw [Set.preimage_image_eq _ wedgeCoordinates.injective]
  exact lorentz_algebra hr had hw hW S L hL _ (ho.preimage wedgeCoordinates.continuous)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
