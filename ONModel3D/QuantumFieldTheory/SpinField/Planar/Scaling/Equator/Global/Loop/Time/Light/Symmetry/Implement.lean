module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Carry
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Extending the two dense vacuum evaluations to one unitary -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Filter
open Lower.Contact (openSquare openSquare_open)

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H}

/-- The two evaluations of the local transport relation on the vacuum
will have dense ranges and equal norms. -/
private def pairs (h : Ambient Ω M) (V : Ultrafilter ι) (ξ : ι → H) (u : ι → Motion H) :
    Submodule ℂ ((H →L[ℂ] H) × (H →L[ℂ] H)) where
  carrier := {p | Local M p.1 ∧ Local M p.2 ∧ Carries V ξ u p.1 p.2}
  zero_mem' := by
    have hh : Local M 0 := ⟨∅,isOpen_empty,Bornology.isBounded_empty,zero_mem _⟩
    refine ⟨hh,hh,carries_iff.mpr ?_⟩
    simp only [Prod.fst_zero,Prod.snd_zero,zero_apply,map_zero,sub_zero]
    exact tendsto_const_nhds
  add_mem' := fun a b =>
    ⟨a.1.add b.1 h.generated,a.2.1.add b.2.1 h.generated,a.2.2.add b.2.2⟩
  smul_mem' := fun z _ a => ⟨a.1.smul z,a.2.1.smul z,a.2.2.smul z⟩

/-- A single unitary realizes both orientations of the local transport. -/
theorem implement (h : Ambient Ω M) (c : Condition Ω M V ξ)
    (hp : Models V ξ u M) (hn : Models V ξ u⁻¹ M) :
    ∃ v : Motion H, ∀ {A B : H →L[ℂ] H}, Local M A → Local M B →
      Carries V ξ u A B → v (A Ω) = B Ω := by
  let S := pairs h V ξ u
  let a : S →ₗ[ℂ] H := {
    toFun := fun p => p.val.1 Ω
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let b : S →ₗ[ℂ] H := {
    toFun := fun p => p.val.2 Ω
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he (p : S) : ‖b p‖ = ‖a p‖ :=
    p.property.2.2.norm h c p.property.1 p.property.2.1
  have hc := h.cyclic (openSquare 0 1) (openSquare_open _ _) (square_nonempty _ one_pos)
  have ha : DenseRange a := by
    intro x
    refine closure_mono ?_ (hc x)
    rintro _ ⟨A,rfl⟩
    have hA : Local M A.val := ⟨_,openSquare_open _ _,square_bounded _ _,A.property⟩
    obtain ⟨B,hB,hAB⟩ := hp.lift h c hA
    exact ⟨⟨(A.val,B),hA,hB,hAB⟩,rfl⟩
  have hb : DenseRange b := by
    intro x
    refine closure_mono ?_ (hc x)
    rintro _ ⟨B,rfl⟩
    have hB : Local M B.val := ⟨_,openSquare_open _ _,square_bounded _ _,B.property⟩
    obtain ⟨A,hA,hBA⟩ := hn.lift h c hB
    have hAB := hBA.inv
    rw [inv_inv] at hAB
    exact ⟨⟨(A,B.val),hA,hB,hAB⟩,rfl⟩
  let f := LinearEquiv.refl ℂ S
  refine ⟨f.extendOfIsometry a b ha hb he,?_⟩
  intro A B hA hB hAB
  exact f.extendOfIsometry_eq a b ha hb he ⟨(A,B),hA,hB,hAB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
