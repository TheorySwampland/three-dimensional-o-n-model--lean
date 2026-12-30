module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Entry

/-! The auxiliary matrix and arbitrary local matrices over the physical
algebra are local in the amplified model. The complement of the auxiliary
matrix and a diagonal algebra is the diagonal complementary algebra. -/

public section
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

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ι → ℕ}
    (hn : Tendsto n U atTop)

omit [∀ i, CompleteSpace (E i)] in
include hn in
theorem operator_diag {T : Ultra.operators (fun i => Space α (E i))} {Y : Ultra.operators E}
    (h : ∀ᶠ i in U, T.val i = diag α (Y.val i)) (a : α) (x : Ultra.Space U E) :
    Ultra.operator U T (putVector U a x) = putVector U a (Ultra.operator U Y x) := by
  obtain ⟨X,rfl⟩ := Ultra.vector_surjective U hn x
  rw [putVector_vector,Ultra.operator_vector,Ultra.operator_vector,putVector_vector]
  refine Ultra.vector_eq U ?_
  filter_upwards [h] with i hi
  change T.val i (put a (X.val i)) = put a (Y.val i (X.val i))
  rw [hi,diag_put]

omit [∀ i, CompleteSpace (E i)] in
theorem pullback_diag {T : Ultra.operators (fun i => Space α (E i))} {Y : Ultra.operators E}
    (h : ∀ᶠ i in U, T.val i = diag α (Y.val i)) :
    Recover.pullback (amplify α hn J) (Ultra.operator U T) =
      diag α (Recover.pullback J (Ultra.operator U Y)) := by
  refine entry_ext fun a b => ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [entry_apply,← inner_put_left,Recover.pullback_inner,amplify_put,amplify_put,
    operator_diag hn h,inner_putVector hn,entry_apply,diag_put,put_apply]
  split
  · rw [Recover.pullback_inner]
  · rw [inner_zero_right]

variable [Nonempty α]

theorem cap_copies (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (A : VonNeumannAlgebra H) :
    cap (Amplification.lift α A) (ancilla α H) = Amplification.lift α A.commutant := by
  refine le_antisymm ?_ (ampli_apart α (A := A) (B := A.commutant) (show Apart A A.commutant by
    rw [Apart,VonNeumannAlgebra.commutant_commutant])).symm
  intro T hT
  rw [cap,commutant_join] at hT
  have he : T ∈ (ancilla α H).commutant := hT.2
  rw [ancilla,VonNeumannAlgebra.commutant_commutant] at he
  obtain ⟨a,_,rfl⟩ := mem_lift.mp he
  refine diag_mem _ ?_
  let j := Classical.arbitrary α
  simpa only [entry_diag] using commutes_copies.mp hT.1 j j

theorem pullback_copies {T : Ultra.operators (fun i => Space α (E i))}
    (h : ∀ Z : Ultra.operators E, (∀ᶠ i in U, Z.val i ∈ D i) →
      Recover.pullback J (Ultra.operator U Z) ∈ A)
    (hT : ∀ᶠ i in U, T.val i ∈ Amplification.lift α (D i)) :
    Recover.pullback (amplify α hn J) (Ultra.operator U T) ∈ Amplification.lift α A := by
  let j := Classical.arbitrary α
  let Y := entryFamily T j j
  have he : ∀ᶠ i in U, Y.val i ∈ D i ∧ T.val i = diag α (Y.val i) := by
    filter_upwards [hT] with i hi
    obtain ⟨a,ha,he⟩ := mem_lift.mp hi
    change entry (T.val i) j j ∈ _ ∧ _ = diag α (entry (T.val i) j j)
    rw [← he,entry_diag]
    exact ⟨ha,rfl⟩
  rw [pullback_diag hn (he.mono fun _ hi => hi.2)]
  exact diag_mem _ (h _ (he.mono fun _ hi => hi.1))

theorem local_ancilla (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (J : H →ₗᵢ[ℂ] Ultra.Space U E) :
    Local (amplify α hn J) (ancilla α H) (fun i => ancilla α (E i)) := by
  intro T hT
  simp only [ancilla,VonNeumannAlgebra.commutant_commutant] at hT ⊢
  exact pullback_copies hn (fun _ _ => trivial) hT

theorem Local.matrix (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (h : Local J A D) :
    Local (amplify α hn J) (ampli α A) (fun i => ampli α (D i)) := by
  intro T hT
  change Recover.pullback _ _ ∈ cap (Amplification.lift α A) (ancilla α H)
  rw [cap_copies]
  refine pullback_copies hn h ?_
  filter_upwards [hT] with i hi
  rw [← cap_copies]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
