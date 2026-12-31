module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Observation

/-! Pulling a separated product into the unit sphere preserves distinctness. The functional only needs to agree with the kernel on the separated span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical.Interaction (Kernel)

variable {J : Type} [CommRing J]

theorem undo_undo (q : Sphere) : undo (undo q) = q := by
  refine Prod.ext ?_ (Subtype.ext (inv_inv _))
  change -((q.2.val⁻¹)⁻¹ • -(q.2.val⁻¹ • q.1)) = q.1
  rw [inv_inv,smul_neg,neg_neg,smul_inv_smul₀ q.2.property.ne']

theorem affine_undo (q : Sphere) (y : Space J) : affine J q (affine J (undo q) y) = y := by
  simpa only [undo_undo] using undo_affine (undo q) y

theorem affine_inside (q : Sphere) {y : Space J} (hy : y ∈ inside J) :
    affine J q y ∈ inside J := by
  refine Submodule.span_induction (p := fun y _ => affine J q y ∈ inside J) ?_
    (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ a ha) hy
  rintro _ ⟨w,hw,rfl⟩
  let v : Family := ⟨w.1,fun i => .inl (placeLeg q (w.2 i).pin)⟩
  have hv : Interior v := by
    refine ⟨fun _ => rfl,fun i j he => hw.2 ?_⟩
    have hp (i : Fin w.1) : (w.2 i).pin.1 = (w.2 i).center := by cases w.2 i <;> rfl
    change q.1 + q.2.val • (w.2 i).pin.1 = q.1 + q.2.val • (w.2 j).pin.1 at he
    rw [hp,hp] at he
    exact smul_right_injective _ q.2.property.ne' (add_left_cancel he)
  exact Submodule.subset_span ⟨v,hv,(affine_product J q w).symm⟩

def Agrees (L : Space ℝ →ₗ[ℝ] ℝ) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ y ∈ inside ℝ, L y = Mobius.Table.value K (encode Δ y)

theorem Agrees.pull {L : Space ℝ →ₗ[ℝ] ℝ} {K : Kernel 2} {Δ : ℝ}
    (h : Agrees L K Δ) (hs : Similar L) (q : Sphere) {y : Space ℝ} (hy : y ∈ inside ℝ) :
    L y = Mobius.Table.value K (encode Δ (affine ℝ (undo q) y)) :=
  (hs _ _).symm.trans (h _ (affine_inside (undo q) hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
