module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Pulse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Density

/-! An approximate identity moves a weak commutation relation from
small product letters to every compact real test in the region. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Vacuum Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Probe (Letter)
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)}

private def prependVector (hr : A.IsRegular) (i : Fin 2) (w : Word 2 (Fin 2)) :
    Window 2 →L[ℂ] E where
  toFun f := (A.act i f (A.word w A.vacuum)).val
  map_add' f g := by simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
  map_smul' c f := by
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, RingHom.id_apply]
  cont := hr.continuous i (A.word w A.vacuum)

private def weakSlot (hr : A.IsRegular) (B : E →L[ℂ] E) (i : Fin 2) (w v : Word 2 (Fin 2)) :
    Window 2 →L[ℂ] ℂ :=
  let F := prependVector hr i w
  (innerSL ℂ (B (A.vector w))).comp (prependVector hr i v) -
    { toFun := fun f => ⟪B (F (JointField.conjugate f)),A.vector v⟫_ℂ
      map_add' f g := by simp only [map_add, inner_add_left]
      map_smul' c f := by
        have h : JointField.conjugate (c • f) = conj c • JointField.conjugate f := by
          apply SchwartzMap.ext
          intro x
          change conj (c * f x) = conj c * conj (f x)
          exact map_mul _ _ _
        simp only [h, map_smul, inner_smul_left, starRingEnd_self_apply,
          RingHom.id_apply, smul_eq_mul]
      cont := ((B.continuous.comp F.continuous).comp JointField.conjugate.continuous).inner continuous_const }

private theorem weakSlot_real (hr : A.IsRegular) (B : E →L[ℂ] E) (i : Fin 2)
    (w v : Word 2 (Fin 2)) (f : RealTest) :
    weakSlot hr B i w v (JointField.complexify f) =
      ⟪B (A.vector w),A.vector ((i,JointField.complexify f) :: v)⟫_ℂ -
        ⟪B (A.vector ((i,JointField.complexify f) :: w)),A.vector v⟫_ℂ := by
  have he : JointField.conjugate (JointField.complexify f) = JointField.complexify f :=
    SchwartzMap.ext fun x => Complex.conj_ofReal (f x)
  unfold weakSlot
  change _ - ⟪B (prependVector hr i w (JointField.conjugate (JointField.complexify f))),
    A.vector v⟫_ℂ = _
  rw [he]
  rfl

theorem weak_on_letters (hr : A.IsRegular) {B : E →L[ℂ] E} {D : Set (Point 2)}
    {Evt : Letter → Prop}
    (he : ∀ (i : Fin 2) (f : RealTest), Projection.Inside D f →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ tsupport ⇑f, Evt (⟨i,n,Reading.event x⟩ : Letter))
    (h : ∀ w v : List Letter, ∀ b, Evt b →
      ⟪B (A.vector (w.map Letter.entry)),A.vector (b.entry :: v.map Letter.entry)⟫_ℂ =
        ⟪B (A.vector (b.entry :: w.map Letter.entry)),A.vector (v.map Letter.entry)⟫_ℂ)
    (i : Fin 2) {f : RealTest} (hf : Projection.Inside D f) (w v : List Letter) :
    ⟪B (A.vector (w.map Letter.entry)),A.vector ((i,JointField.complexify f) :: v.map Letter.entry)⟫_ℂ =
      ⟪B (A.vector ((i,JointField.complexify f) :: w.map Letter.entry)),A.vector (v.map Letter.entry)⟫_ℂ := by
  let L := weakSlot hr B i (w.map Letter.entry) (v.map Letter.entry)
  have hc : HasCompactSupport ⇑(JointField.complexify f) := hf.1.comp_left Complex.ofReal_zero
  have hs : tsupport ⇑(JointField.complexify f) ⊆ tsupport ⇑f :=
    tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f
  have hz := Letter.dense_of_eventually i hc L (by
    filter_upwards [he i f hf] with n hn x hx
    let b : Letter := ⟨i,n,Reading.event x⟩
    change weakSlot hr B i (w.map Letter.entry) (v.map Letter.entry) (JointField.complexify b.test) = 0
    rw [weakSlot_real]
    exact sub_eq_zero.mpr (h w v b (hn x (hs hx))))
  exact sub_eq_zero.mp ((weakSlot_real hr B i _ _ f).symm.trans hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
