module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Kernel

/-! Produce the exact neutral lifts and complementary Green operator
needed by the potential recursion. Joint surjectivity of all the
other energy readings is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Module.End ℝ E} {J : E →ₗ[ℝ] (ι → ℝ)}

def row (J : E →ₗ[ℝ] (ι → ℝ)) (i : ι) : Dual ℝ E := (LinearMap.proj i).comp J

theorem split (hj : ∀ x, J (P x) = J x) (hs : Function.Surjective J)
    (hinv : ∀ x, J x = 0 → ∃ y, J y = 0 ∧ y - P y = x) :
    ∃ U G, Center.Splits P U (row J) G := by
  obtain ⟨B,hB,h⟩ := solver hj hinv
  choose v hv using fun i => hs (Pi.single i 1)
  let U (i) := v i - B (v i - P (v i))
  have hJ (i) : J (U i) = Pi.single i 1 := by
    unfold U
    rw [map_sub,hB,hv,sub_zero]
  have hP (i) : P (U i) = U i := by
    have he := h (v i - P (v i)) (by rw [map_sub,hj,sub_self])
    have ht : P (B (v i - P (v i))) = B (v i - P (v i)) - (v i - P (v i)) := by
      exact (sub_sub_cancel _ _).symm.trans (congrArg (B (v i - P (v i)) - ·) he)
    unfold U
    rw [map_sub,ht]
    abel
  let D : Module.End ℝ E := LinearMap.id - ∑ i, (row J i).smulRight (U i)
  have hD (x) : D x = x - ∑ i, row J i x • U i := by
    simp only [D,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
      LinearMap.smulRight_apply]
  have hz (x) : J (D x) = 0 := by
    rw [hD,map_sub,map_sum]
    funext i
    simp [map_smul,hJ,Finset.sum_apply,row,Pi.single_apply]
  refine ⟨U,B.comp D,hP,?_,?_,fun x => (h _ (hz x)).trans (hD x)⟩
  · intro i j
    change J (U j) i = _
    rw [hJ,Pi.single_apply]
  intro i x
  exact congrFun (hB (D x)) i

variable {α : Type*} [Finite α] {W : α → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {L : ∀ i, E →ₗ[ℝ] W i} {γ : α → ℝ}

theorem split_of_kernel (hj : ∀ x, J (P x) = J x) (hs : Function.Surjective J)
    (hl : ∀ i x, L i (P x) = γ i • L i x) (hn : ∀ i, γ i ≠ 1)
    (h : ∀ x, J x = 0 → (∀ i, L i x = 0) → ∃ y, J y = 0 ∧ y - P y = x) :
    ∃ U G, Center.Splits P U (row J) G :=
  split hj hs (eliminate hj hl hn h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
