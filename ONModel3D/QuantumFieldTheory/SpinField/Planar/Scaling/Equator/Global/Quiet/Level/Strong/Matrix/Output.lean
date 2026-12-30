module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Limit
public import UniqueCFT.Entropy.WordTransfer

/-! A single finite output is valid against every partner recovered on
both sides. Its dimension is that of the physical matrix factor, and
the implementing unitaries belong to the sampled local algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

/-- Interior and exterior recovery on the same varying regions. -/
structure Matches (J : H →ₗᵢ[ℂ] Ultra.Space U E) (A : VonNeumannAlgebra H)
    (D : ∀ i, VonNeumannAlgebra (E i)) : Prop where
  inside : Local J A D
  outside : Local J A.commutant (fun i => (D i).commutant)

/-- A matrix output registered in a pure auxiliary system. -/
def output {d : ℕ} [NeZero d] (u : unitary (Space (Fin d) H →L[ℂ] Space (Fin d) H))
    (x : H) (P : VonNeumannAlgebra H) : ℝ :=
  mutualInfo (motion u (put 0 x)) (ancilla (Fin d) H) (Amplification.lift (Fin d) P)

theorem Local.exchange_section {n : ι → ℕ} (hn : Tendsto n U atTop) (h : Local J A D)
    {X : Ultra.sections E} {Ω : H} (he : Ultra.vector U X = J Ω)
    {F : VonNeumannAlgebra H} {d : ℕ} [NeZero d] (e : Chart F d) (hf : F ≤ A) :
    ∃ u : ∀ i, unitary (Space (Fin d) (E i) →L[ℂ] Space (Fin d) (E i)),
      (∀ i, (u i).val ∈ ampli (Fin d) (D i)) ∧
      Ultra.vector U (Ultra.act (unitaryFamily u) (putSection (0 : Fin d) X)) =
        amplify (Fin d) hn J (motion (swap e) (put 0 Ω)) := by
  obtain ⟨u,hu,hv⟩ := (h.matrix hn (Fin d)).unitary_action hn
    (u := swap e) (exchange_mem e hf) (put 0 Ω)
  refine ⟨u,hu,?_⟩
  rw [← Ultra.operator_vector,← putVector_vector,he,← amplify_put hn]
  exact hv

theorem Local.output_limit {n : ι → ℕ} (hn : Tendsto n U atTop) (h : Local J A D)
    {X : Ultra.sections E} {Ω : H} (hx : ∀ i, ‖X.val i‖ = 1) (hΩ : ‖Ω‖ = 1)
    (he : Ultra.vector U X = J Ω) {F : VonNeumannAlgebra H} {d : ℕ} [NeZero d]
    (e : Chart F d) (hf : F ≤ A) :
    ∃ u : ∀ i, unitary (Space (Fin d) (E i) →L[ℂ] Space (Fin d) (E i)),
      (∀ i, (u i).val ∈ ampli (Fin d) (D i)) ∧
      ∀ (P : VonNeumannAlgebra H) (Q : ∀ i, VonNeumannAlgebra (E i)), Matches J P Q →
        Apart P F → Tendsto (fun i => output (u i) (X.val i) (Q i)) U (𝓝 (mutualInfo Ω F P)) := by
  obtain ⟨u,hu,hv⟩ := h.exchange_section hn he e hf
  let Y := Ultra.act (unitaryFamily u) (putSection (0 : Fin d) X)
  let y := motion (swap e) (put 0 Ω)
  have hy : ‖y‖ = 1 := by unfold y; rw [LinearIsometryEquiv.norm_map,put_norm,hΩ]
  have hY : Ultra.vector U Y = amplify (Fin d) hn J y := hv
  have hZ (i) : ‖Y.val i‖ = 1 := by
    change ‖(u i).val (put 0 (X.val i))‖ = 1
    rw [Unitary.norm_map,put_norm,hx]
  refine ⟨u,hu,fun P Q hQ hp => ?_⟩
  rw [← exchange_info 0 e hΩ hp]
  have ht := hQ.inside.auxiliary_limit hn hQ.outside hΩ hx hY hy hZ
  exact ht.congr fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
