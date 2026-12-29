module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Support
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-! A finite ordered product can be compressed one piece at a time
when each earlier row allows the entire remaining product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Loop.Time.Light Loop.Time.Light.Recover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y : E →L[ℂ] E}

private theorem pullback_one (V : H →ₗᵢ[ℂ] E) : pullback V (1 : E →L[ℂ] E) = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner]
  exact V.inner_map_map x y

/-- The tail and the tail followed by the fixed insertion both belong
to the corresponding submonoid. -/
theorem Local.pieces {α : Type*} (F : α → (E →L[ℂ] E)) (B : α → Submonoid (E →L[ℂ] E))
    (s : List α) (hsep : s.Pairwise fun i j => F j ∈ B i)
    (hY : ∀ i ∈ s, Y ∈ B i) (hmem : ∀ i ∈ s, pullback V (F i) ∈ M)
    (hmul : ∀ i ∈ s, ∀ T ∈ B i, pullback V (F i * T) = pullback V (F i) * pullback V T) :
    Local V M Y (s.map F).prod := by
  induction s with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    exact ⟨(pullback_one V).symm ▸ M.one_mem,
      by rw [one_mul,pullback_one,one_mul]⟩
  | cons i s ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsep
    have hp : (s.map F).prod ∈ B i := by
      apply (B i).list_prod_mem
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact hhead j hj
    have hh : Local V M Y (s.map F).prod :=
      ih htail (fun j hj => hY j (List.mem_cons_of_mem i hj))
        (fun j hj => hmem j (List.mem_cons_of_mem i hj))
        (fun j hj => hmul j (List.mem_cons_of_mem i hj))
    have hi : i ∈ i :: s := List.mem_cons_self ..
    rw [List.map_cons,List.prod_cons]
    exact hh.prepend (hmem i hi) (hmul i hi _ hp) (hmul i hi _ ((B i).mul_mem hp (hY i hi)))

end Product

/-- Actual support containments place each ordered tail and the
insertion in the full-space operator submonoid of the earlier row. -/
theorem Local.ultra_pieces {α : Type*} {U : Ultrafilter Index}
    {V : H →ₗᵢ[ℂ] Ultra.Space U Wave.Layer} {M : VonNeumannAlgebra H}
    {Y : Ultra.operators Wave.Layer} (X : α → Ultra.operators Wave.Layer) (P Q : α → Patch)
    (s : List α) (hQ : ∀ i, ∀ᶠ p in U, (Q i).bits p ⊆ Patch.total p)
    (hsep : s.Pairwise fun i j => ∀ᶠ p in U, (P j).bits p ⊆ (Q i).bits p)
    (hY : ∀ i ∈ s, Wave.On U (Q i) Y) (hX : ∀ i ∈ s, Wave.On U (P i) (X i))
    (hmem : ∀ i ∈ s, pullback V (Ultra.operator U (X i)) ∈ M)
    (hmul : ∀ i ∈ s, ∀ T : Ultra.operators Wave.Layer, Wave.On U (Q i) T →
      pullback V (Ultra.operator U (X i) * Ultra.operator U T) =
        pullback V (Ultra.operator U (X i)) * pullback V (Ultra.operator U T)) :
    Local V M (Ultra.operator U Y) (s.map fun i => Ultra.operator U (X i)).prod := by
  let F (i : α) := Ultra.operator U (X i)
  let B (i : α) := region U (Q i) (hQ i)
  refine Local.pieces F B s (List.Pairwise.imp_of_mem ?_ hsep)
    (fun i hi => ⟨Y,hY i hi,rfl⟩) hmem ?_
  · intro i j _ hj hij
    exact ⟨X j,(hX j hj).mono hij (hQ i),rfl⟩
  · intro i hi T hT
    obtain ⟨Z,hZ,rfl⟩ := hT
    exact hmul i hi Z hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
