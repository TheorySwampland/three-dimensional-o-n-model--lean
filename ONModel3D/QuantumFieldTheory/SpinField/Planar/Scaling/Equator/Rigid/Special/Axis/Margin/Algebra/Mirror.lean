module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import UniqueCFT.Entropy.Pulse.NotchTransport

/-! An antiunitary acting by reflected tests on vacuum words transports the magnetic local algebras. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Projection (field Inside Pulses)
open Equator.Projection.Entire (Letter System letter vector word)
open Equator.Projection.Gevrey (windows tests)
open Transfer (mapTests)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} (S : System J (windows (5/4))) (C : Conjugation E)
    (e : Point 2 ≃L[ℝ] Point 2) (φ : SchwartzMap (Point 2) ℂ → SchwartzMap (Point 2) ℂ)
    (hφ : ∀ f x, φ f x = conj (f (e x)))
    (hword : ∀ w, C.act (J.vector w) = J.vector (mapTests φ w))

include hφ hword

private theorem conjugation_algebra_le (D : Set (Point 2)) (ho : IsOpen D) :
    C.image (S.algebra D) ≤ S.algebra (e ⁻¹' D) := by
  let M := S.algebra (e ⁻¹' D)
  have hP : Pulses J M (e ⁻¹' D) := S.pulses (tests (by norm_num) (ho.preimage e.continuous))
  suffices hle : S.algebra D ≤ C.image M by
    simpa only [C.image_twice] using C.image_mono hle
  apply (MagneticNet.algebra_le S).mpr
  intro p hp t
  apply pulse_mem_of_weak_words S p _ t
  intro B hB u v
  rw [← C.image_commutant,C.mem_image] at hB
  have hBact (x : E) : C.act (B x) = C.push B (C.act x) := by
    rw [C.push_apply,C.twice]
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e p.2.val
  have hf : Inside (e ⁻¹' D) f := by
    refine ⟨hp.1.comp_homeomorph e.toHomeomorph,?_⟩
    change tsupport (⇑p.2.val ∘ e.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact Set.preimage_mono hp.2
  let s (w : List (Letter (windows (5/4)))) : J.domain :=
    J.word (mapTests φ (word w)) J.vacuum
  have hs (w : List (Letter (windows (5/4)))) : C.act (vector J w) = (s w).val :=
    hword (word w)
  have hfield (w : List (Letter (windows (5/4)))) :
      C.act (vector J (p :: w)) = (field J p.1 f (s w)).val := by
    rw [hs]
    have hc : φ (JointField.complexify p.2.val) = JointField.complexify f := by
      apply SchwartzMap.ext
      intro x
      simp only [hφ,JointField.complexify,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply,
        Complex.conj_ofReal,f,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply]
    have he : mapTests φ (word (p :: w)) =
        (p.1,JointField.complexify f) :: mapTests φ (word w) := by
      simp only [mapTests,Equator.Projection.Entire.word,List.map_cons,letter,hc]
    unfold s
    rw [he]
    rfl
  have hweak := hP.weak p.1 hf (C.push B) hB (s u) (s v)
  calc
    ⟪B (vector J u),vector J (p :: v)⟫_ℂ =
        ⟪C.act (vector J (p :: v)),C.act (B (vector J u))⟫_ℂ := (C.inner_eq _ _).symm
    _ = ⟪C.act (vector J v),C.act (B (vector J (p :: u)))⟫_ℂ := by
      rw [hBact (vector J u),hBact (vector J (p :: u)),hfield v,hfield u,hs u,hs v]
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hweak
    _ = ⟪B (vector J (p :: u)),vector J v⟫_ℂ := C.inner_eq _ _

/-- The algebras in spacetime test coordinates transform by an involutive real linear reflection. -/
theorem conjugation_algebra (he : Function.Involutive e) (D : Set (Point 2)) (ho : IsOpen D) :
    C.image (S.algebra D) = S.algebra (e ⁻¹' D) := by
  apply le_antisymm (conjugation_algebra_le S C e φ hφ hword D ho)
  have hr := C.image_mono (conjugation_algebra_le S C e φ hφ hword (e ⁻¹' D)
    (ho.preimage e.continuous))
  have hD : e ⁻¹' (e ⁻¹' D) = D := by
    ext x
    change e (e x) ∈ D ↔ x ∈ D
    rw [he x]
  rwa [C.image_twice,hD] at hr

/-- A joint word conjugation reflecting time and the longitudinal coordinate implements the wedge mirror. -/
theorem mirror_image (he : ∀ x, e x = ![-x 0,-x 1,x 2])
    (O : Set UniqueCFT.Geometry.Wedge.Point) (ho : IsOpen O) :
    C.image ((MagneticNet.net S).alg O) =
      (MagneticNet.net S).alg (UniqueCFT.Geometry.Wedge.reflect ⁻¹' O) := by
  have hinv : Function.Involutive e := by
    intro x
    rw [he (e x),he x]
    ext i
    fin_cases i <;> simp
  have hcoord (x : Point 2) :
      wedgeCoordinates (e x) = UniqueCFT.Geometry.Wedge.reflect (wedgeCoordinates x) := by
    rw [wedgeCoordinates_apply,wedgeCoordinates_apply,he]
    simp only [UniqueCFT.Geometry.Wedge.ofSpaceTime,UniqueCFT.Geometry.Wedge.reflect,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  change C.image (S.algebra (wedgeCoordinates ⁻¹' O)) =
    S.algebra (wedgeCoordinates ⁻¹' (UniqueCFT.Geometry.Wedge.reflect ⁻¹' O))
  rw [conjugation_algebra S C e φ hφ hword hinv _ (ho.preimage wedgeCoordinates.continuous)]
  congr 1
  ext x
  change wedgeCoordinates (e x) ∈ O ↔ UniqueCFT.Geometry.Wedge.reflect (wedgeCoordinates x) ∈ O
  rw [hcoord]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
