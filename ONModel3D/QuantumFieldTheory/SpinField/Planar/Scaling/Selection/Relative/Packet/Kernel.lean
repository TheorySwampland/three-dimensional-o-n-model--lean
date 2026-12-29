module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Section
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-! To invert the centered difference it suffices to invert it on
the common kernel of the low energy readings. Each other low mode
can be removed by one affine polynomial in the block operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Module LinearMap Finset

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {P : Module.End ℝ E} {J : E →ₗ[ℝ] V}
    {α : Type*} {W : α → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {L : ∀ i, E →ₗ[ℝ] W i} {γ : α → ℝ}

theorem eliminate [Finite α] (hj : ∀ x, J (P x) = J x)
    (hl : ∀ i x, L i (P x) = γ i • L i x) (hn : ∀ i, γ i ≠ 1)
    (hs : ∀ x, J x = 0 → (∀ i, L i x = 0) → ∃ y, J y = 0 ∧ y - P y = x)
    (x : E) (hx : J x = 0) : ∃ y, J y = 0 ∧ y - P y = x := by
  classical
  let := Fintype.ofFinite α
  have aux (s : Finset α) : ∀ x, J x = 0 → (∀ i ∉ s, L i x = 0) →
      ∃ y, J y = 0 ∧ y - P y = x := by
    induction s using Finset.induction_on with
    | empty => exact fun v hv he => hs v hv (fun i => he i (notMem_empty _))
    | @insert i s _ ih =>
      intro v hv he
      let z := (1-γ i)⁻¹ • v
      have hz : J z = 0 := by rw [show z = (1-γ i)⁻¹ • v from rfl,map_smul,hv,smul_zero]
      have h₀ : J (v - (z - P z)) = 0 := by rw [map_sub,map_sub,hj,hv,sub_self,sub_zero]
      have hm (j : α) (hjs : j ∉ s) : L j (v - (z - P z)) = 0 := by
        rw [map_sub,map_sub,hl,show z = (1-γ i)⁻¹ • v from rfl,map_smul]
        by_cases hj : j = i
        · subst j
          have hγ := sub_ne_zero.mpr (hn i).symm
          have hs (y : W i) : (1-γ i) • y = y - γ i • y := by rw [sub_smul,one_smul]
          rw [← hs,smul_smul,mul_inv_cancel₀ hγ,one_smul,sub_self]
        rw [he j (by simp [hj,hjs]),smul_zero,smul_zero,sub_zero,sub_zero]
      obtain ⟨u,hu,hu'⟩ := ih _ h₀ hm
      refine ⟨u+z,by rw [map_add,hu,hz,zero_add],?_⟩
      rw [map_add,add_sub_add_comm,hu',sub_add_cancel]
  exact aux univ x hx fun i hi => (hi (mem_univ _)).elim

theorem solver (hj : ∀ x, J (P x) = J x)
    (hs : ∀ x, J x = 0 → ∃ y, J y = 0 ∧ y - P y = x) :
    ∃ G : Module.End ℝ E, (∀ x, J (G x) = 0) ∧ ∀ x, J x = 0 → G x - P (G x) = x := by
  let K := ker J
  let A := (LinearMap.id - P : Module.End ℝ E).restrict
    (show ∀ x ∈ K, x - P x ∈ K from fun x _ => mem_ker.mpr (by rw [map_sub,hj,sub_self]))
  have ha : Function.Surjective A := by
    intro x
    obtain ⟨y,hy,he⟩ := hs x.val x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  obtain ⟨B,hB⟩ := A.exists_rightInverse_of_surjective (range_eq_top.mpr ha)
  obtain ⟨R,hR⟩ := B.exists_extend
  refine ⟨K.subtype.comp R,fun x => (R x).property,fun x hx => ?_⟩
  let y : K := ⟨x,hx⟩
  have he : R x = B y := DFunLike.congr_fun hR y
  exact congrArg Subtype.val ((congrArg A he).trans (DFunLike.congr_fun hB y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
