module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Lift

/-! Equality on plain moments gives equality after every cut and
endpoint inversion, even for two different changes of scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Letter.Period.Magnetic
open Speed.Depth.Radial.Magnetic.Word
open Mark (Book word moment gram Leg)
open Mark.Source (list)

variable {κ R J : Type} [CommRing R] [Algebra ℝ R] [CommRing J] [Algebra ℝ J]
    (φ : R →ₐ[ℝ] J) (L : Mark.Space R →ₗ[R] R)

def push : Mark.Space J →ₗ[J] J :=
  Cut.Free.functional (fun m : Multiset Leg => φ (moment L (list id m)))

theorem aligned : Print.Aligned φ.toRingHom L (push φ L) := by
  refine ⟨φ.commutes,fun w => ?_⟩
  rw [moment,push,moment,word,word,Cut.Free.functional_finset]
  exact congrArg (fun u => φ (L u)) (Short.Free.list_pins R w).symm

variable [Fintype κ] {F : Frame κ} {b : Book κ} {D : Module.End R (κ → R)}
    {X : Family → R} {φ L} {ψ : R →ₐ[ℝ] J}

theorem transfer (hp : b.Printed L D F X) (hd : ∀ y, gram F L (D y) = y)
    (he : ∀ w, φ (moment L w) = ψ (moment L w)) (β : ℝ) (t : F.Tone) :
    φ (Print.scaled F X β t) = ψ (Print.scaled F X β t) := by
  have h := aligned ψ L
  have h' : Print.Aligned φ.toRingHom L (push ψ L) :=
    ⟨φ.commutes,fun w => (he w).trans (h.moment w)⟩
  have hr := h'.printed hp
  rw [h'.unique hd (h.dual hd)] at hr
  rw [Print.scaled,map_mul,map_mul,φ.commutes,ψ.commutes]
  exact congrArg (_ * ·) (Print.same hr (h.printed hp) t.val.property.1 t.property)

theorem plain (hf : Fit F) (hp : b.Printed L D F X) (β : ℝ)
    (he : ∀ t, φ (Print.scaled F X β t) = ψ (Print.scaled F X β t))
    (t : F.Tone) (ht : Plain t.val.val) :
    φ (moment L t.val.val) = ψ (moment L t.val.val) := by
  have h : X t.val.val = moment L t.val.val := by
    rw [b.state_eq L D hp t.val.property.1 t.property,b.plain L D hf t.val.property.1 ht]
    rfl
  rw [← h,← Print.unweight F X β t,map_mul,map_mul,φ.commutes,ψ.commutes,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
end
