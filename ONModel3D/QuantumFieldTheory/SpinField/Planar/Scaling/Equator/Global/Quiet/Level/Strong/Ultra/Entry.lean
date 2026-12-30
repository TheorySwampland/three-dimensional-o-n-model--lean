module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Amplify

/-! Compressing a matrix of bounded operator families is equivalent to
compressing each entry. Locality of the physical model therefore passes
to any fixed number of copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ι → ℕ}
    (hn : Tendsto n U atTop)

omit [CompleteSpace H] in
theorem entry_norm (T : Space α H →L[ℂ] Space α H) (a b : α) : ‖entry T a b‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  rw [entry_apply]
  exact (PiLp.norm_apply_le _ _).trans ((T.le_opNorm _).trans_eq (by rw [put_norm]))

def entryFamily (T : Ultra.operators (fun i => Space α (E i))) (a b : α) : Ultra.operators E :=
  ⟨fun i => entry (T.val i) a b,by
    obtain ⟨C,hC⟩ := T.property
    exact ⟨C,fun i => (entry_norm _ _ _).trans (hC i)⟩⟩

theorem pullback_entry (J : H →ₗᵢ[ℂ] Ultra.Space U E)
    (T : Ultra.operators (fun i => Space α (E i))) (a b : α) :
    entry (Recover.pullback (amplify α hn J) (Ultra.operator U T)) a b =
      Recover.pullback J (Ultra.operator U (entryFamily T a b)) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [entry_apply,← inner_put_left,Recover.pullback_inner,Recover.pullback_inner,amplify_put,amplify_put]
  obtain ⟨X,hX⟩ := Ultra.vector_surjective U hn (J x)
  obtain ⟨Y,hY⟩ := Ultra.vector_surjective U hn (J y)
  rw [← hX,← hY,putVector_vector,putVector_vector]
  refine tendsto_nhds_unique (Ultra.matrix_element U T _ _)
    ((Ultra.matrix_element U (entryFamily T a b) X Y).congr fun i => ?_)
  exact (inner_put_left a (X.val i) (T.val i (put b (Y.val i)))).symm

variable [Nonempty α] {T : Space α H →L[ℂ] Space α H}

theorem commutes_copies :
    T ∈ (Amplification.lift α A).commutant ↔ ∀ a b, entry T a b ∈ A.commutant := by
  constructor
  · intro h a b
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro X hX
    rw [← left,← right,VonNeumannAlgebra.mem_commutant_iff.mp h _ (diag_mem _ hX)]
  · intro h
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro W hw
    obtain ⟨X,hX,rfl⟩ := mem_lift.mp hw
    refine entry_ext fun i j => ?_
    rw [left,right,VonNeumannAlgebra.mem_commutant_iff.mp (h i j) X hX]

variable [∀ i, CompleteSpace (E i)] {D : ∀ i, VonNeumannAlgebra (E i)}

theorem Local.copies (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (h : Local J A D) :
    Local (amplify α hn J) (Amplification.lift α A) (fun i => Amplification.lift α (D i)) := by
  intro T hT
  refine commutes_copies.mpr fun a b => ?_
  rw [pullback_entry]
  exact h _ (hT.mono fun _ hi => commutes_copies.mp hi a b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
