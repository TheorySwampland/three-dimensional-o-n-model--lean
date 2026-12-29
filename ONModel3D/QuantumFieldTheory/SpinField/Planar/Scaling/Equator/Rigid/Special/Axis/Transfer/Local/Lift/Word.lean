module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint

/-! Keeping the inserted letter fixed, extend its matrix identity
from the product-letter words to arbitrary polynomial vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open Probe (Letter)
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)

include hr had hw

private theorem letter_pair_extend (p : JointField.Letter 2 (Fin 2)) (F G : E →L[ℂ] ℂ)
    (h : ∀ w : List Letter, F (A.vector (w.map Letter.entry)) =
      G (A.vector (p :: w.map Letter.entry))) (w : Word 2 (Fin 2)) :
    F (A.vector w) = G (A.vector (p :: w)) := by
  let l := labels w
  let b : Fin (w.length + 1) → Fin 2 := Fin.cons p.1 l
  obtain ⟨J,hJ,_⟩ := Projection.Reeh.joint l hr had hw
  obtain ⟨K,hK,_⟩ := Projection.Reeh.joint b hr had hw
  let P := (F.comp J - (G.comp K).comp (SchwartzMap.prependFieldCLMRight p.2)).compContinuousMultilinearMap
    (SchwartzMap.productTensorMLM (E := Point 2) w.length)
  have he (f : Fin w.length → Window 2) :
      P f = F (A.vector (make l f)) - G (A.vector (p :: make l f)) := by
    change F (J (SchwartzMap.productTensor f)) -
      G (K (p.2.prependField (SchwartzMap.productTensor f))) = _
    rw [hJ]
    have ht : p.2.prependField (SchwartzMap.productTensor f) =
        SchwartzMap.productTensor (Fin.cons p.2 f) := by
      ext x
      rw [SchwartzMap.prependField_apply,SchwartzMap.productTensor_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    have hm : make b (Fin.cons p.2 f) = p :: make l f := by
      simpa only [b,Fin.cons_zero,Fin.cons_succ] using make_cons b (Fin.cons p.2 f)
    rw [ht,hK]
    exact congrArg (fun y => F (A.vector (make l f)) - G (A.vector y)) hm
  have hv (u : Fin w.length → Letter) (hu : ∀ i, (u i).color = l i) :
      P (fun i => (u i).entry.2) = 0 := by
    have hm : make l (fun i => (u i).entry.2) = (List.ofFn u).map Letter.entry := by
      rw [make,List.map_ofFn]
      congr 1
      funext i
      exact Prod.ext (hu i).symm rfl
    rw [he,hm]
    exact sub_eq_zero.mpr (h (List.ofFn u))
  have hz := letter_multilinear_zero l P hv (tests w)
  rw [he,show make l (tests w) = w from make_labels_tests w] at hz
  exact sub_eq_zero.mp hz

theorem weak_on_words (B : E →L[ℂ] E) (p : JointField.Letter 2 (Fin 2))
    (h : ∀ w v : List Letter,
      ⟪B (A.vector (w.map Letter.entry)),A.vector (p :: v.map Letter.entry)⟫_ℂ =
        ⟪B (A.vector (p :: w.map Letter.entry)),A.vector (v.map Letter.entry)⟫_ℂ)
    (w v : Word 2 (Fin 2)) :
    ⟪B (A.vector w),A.vector (p :: v)⟫_ℂ = ⟪B (A.vector (p :: w)),A.vector v⟫_ℂ := by
  have hv (u : List Letter) :
      ⟪B (A.vector (u.map Letter.entry)),A.vector (p :: v)⟫_ℂ =
        ⟪B (A.vector (p :: u.map Letter.entry)),A.vector v⟫_ℂ :=
    (letter_pair_extend hr had hw p (innerSL ℂ (B (A.vector (p :: u.map Letter.entry))))
      (innerSL ℂ (B (A.vector (u.map Letter.entry)))) (fun a => (h u a).symm) v).symm
  have h' := letter_pair_extend hr had hw p ((innerSL ℂ (A.vector (p :: v))).comp B)
    ((innerSL ℂ (A.vector v)).comp B) (fun u => by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm]
        using congrArg (starRingEnd ℂ) (hv u)) w
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm]
    using congrArg (starRingEnd ℂ) h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
