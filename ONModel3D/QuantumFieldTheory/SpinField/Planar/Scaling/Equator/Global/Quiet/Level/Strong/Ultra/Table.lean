module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Unitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! Finite-table recovery of local unitaries. Apply the single-vector
result to the diagonal algebra of a finite direct sum. The result gives
one unitary for all vectors and their adjoint tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

theorem diag_unitary (α : Type*) [Fintype α] {a : H →L[ℂ] H}
    (ha : a ∈ unitary (H →L[ℂ] H)) : diag α a ∈ unitary (Space α H →L[ℂ] Space α H) := by
  rw [Unitary.mem_iff,← diag_star,← diag_mul,← diag_mul,(Unitary.mem_iff.mp ha).1,(Unitary.mem_iff.mp ha).2]
  exact ⟨rfl,rfl⟩

theorem extract_unitary {v : unitary (Space α H →L[ℂ] Space α H)}
    (hv : v.val ∈ Amplification.lift α A) :
    ∃ u : unitary (H →L[ℂ] H), u.val ∈ A ∧ v.val = diag α u.val := by
  obtain ⟨a,ha,he⟩ := mem_lift.mp hv
  have hh := Unitary.mem_iff.mp v.property
  rw [← he,← diag_star,← diag_mul,← diag_mul] at hh
  let j := Classical.arbitrary α
  have hu : a ∈ unitary (H →L[ℂ] H) :=
    Unitary.mem_iff.mpr ⟨diag_injective j hh.1,diag_injective j hh.2⟩
  exact ⟨⟨a,hu⟩,ha,he.symm⟩

theorem unitary_operator (U : Ultrafilter ι) (v : ∀ i, unitary (E i →L[ℂ] E i)) :
    Ultra.operator U (unitaryFamily v) ∈ unitary (Ultra.Space U E →L[ℂ] Ultra.Space U E) := by
  let I : Ultra.operators E := ⟨fun _ => 1,1,fun _ => ContinuousLinearMap.norm_id_le⟩
  have hi : Ultra.operator U I = 1 := Ultra.operator_one U (.of_forall fun _ => rfl)
  have hs : Ultra.operator U (unitaryFamily (fun i => star (v i))) =
      star (Ultra.operator U (unitaryFamily v)) :=
    Ultra.operator_adjoint U (.of_forall fun _ => rfl)
  rw [Unitary.mem_iff,← hs]
  constructor
  · exact (Ultra.operator_mul U (C := I)
      (.of_forall fun i => (Unitary.mem_iff.mp (v i).property).1.symm)).symm.trans hi
  · exact (Ultra.operator_mul U (C := I)
      (.of_forall fun i => (Unitary.mem_iff.mp (v i).property).2.symm)).symm.trans hi

variable {n : ι → ℕ} (hn : Tendsto n U atTop)

include hn

theorem Local.unitary_table (h : Local J A D) {u : unitary (H →L[ℂ] H)}
    (hu : u.val ∈ A) (x : α → H) :
    ∃ v : ∀ i, unitary (E i →L[ℂ] E i), (∀ i, (v i).val ∈ D i) ∧
      ∀ a, Ultra.operator U (unitaryFamily v) (J (x a)) = J (u.val (x a)) := by
  let z : Space α H := WithLp.toLp 2 x
  let w : unitary (Space α H →L[ℂ] Space α H) := ⟨diag α u.val,diag_unitary α u.property⟩
  obtain ⟨t,ht,he⟩ := (h.copies hn α).unitary_action hn (u := w) (diag_mem α hu) z
  choose v hv hh using fun i => extract_unitary (ht i)
  obtain ⟨X,hX⟩ := Ultra.vector_surjective U hn (amplify α hn J z)
  let Y := Ultra.act (unitaryFamily t) X
  have hY : Ultra.vector U Y = amplify α hn J (w.val z) := by
    unfold Y
    rw [← Ultra.operator_vector,hX,he]
  refine ⟨v,hv,fun a => ?_⟩
  have hx : Ultra.vector U (component X a) = J (x a) := realize_component hn hX a
  rw [← hx,Ultra.operator_vector]
  refine (Ultra.vector_eq U (.of_forall fun i => ?_)).trans (realize_component hn hY a)
  change (v i).val (X.val i a) = (t i).val (X.val i) a
  rw [hh,diag_apply]

theorem Local.unitary_both (h : Local J A D) {u : unitary (H →L[ℂ] H)}
    (hu : u.val ∈ A) (x : α → H) :
    ∃ v : ∀ i, unitary (E i →L[ℂ] E i), (∀ i, (v i).val ∈ D i) ∧
      ∀ a, Ultra.operator U (unitaryFamily v) (J (x a)) = J (u.val (x a)) ∧
        star (Ultra.operator U (unitaryFamily v)) (J (x a)) = J (star u.val (x a)) := by
  let y (b : α × Bool) := if b.2 then star u.val (x b.1) else x b.1
  obtain ⟨v,hv,he⟩ := h.unitary_table hn hu y
  refine ⟨v,hv,fun a => ⟨he (a,false),?_⟩⟩
  have h₁ := he (a,true)
  have h₂ : u.val (star u.val (x a)) = x a := DFunLike.congr_fun (Unitary.mem_iff.mp u.property).2 _
  change Ultra.operator U (unitaryFamily v) (J (star u.val (x a))) = J (u.val (star u.val (x a))) at h₁
  rw [h₂] at h₁
  rw [← h₁]
  exact DFunLike.congr_fun (Unitary.mem_iff.mp (unitary_operator U v)).1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
