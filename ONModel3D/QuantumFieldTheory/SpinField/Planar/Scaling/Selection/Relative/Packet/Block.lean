module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Stable

/-! The true block sum and the mean-zero symmetry projection give
the splitting used by the integrated posterior, from the left energy
readings and a summable remainder on their common kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference Meet.Reading Meet.Reading.Orbit
open LocalTest (regular)
open Meet.Restart.Layer (advance)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : E →ₗ[ℝ] regular hk} {C : regular hk →ₗ[ℝ] E}
    {J : E →ₗ[ℝ] (ι → ℝ)} {α : Type*} [Finite α] {W : α → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {L : ∀ i, E →ₗ[ℝ] W i} {γ : α → ℝ}

theorem advance_split (hh : Homogeneous q) (e : Estimates hk)
    (hI : ∀ x, C (I x) = x) (hC : Extends (I.comp C))
    (hinv : ∀ x, I (C (advance hh e (I x))) = advance hh e (I x))
    (hJ : Controlled (J.comp C)) (hj : ∀ x, J (C (advance hh e (I x))) = J x)
    (hs : Function.Surjective J)
    (hl : ∀ i x, L i (C (advance hh e (I x))) = γ i • L i x) (hn : ∀ i, γ i ≠ 1)
    (ha : ∀ x, J x = 0 → (∀ i, L i x = 0) →
      Absolute fun n : ℕ => (advance hh e ^ n) (I x)) :
    ∃ U G, Center.Splits (C.comp ((advance hh e).comp I)) U (row J) G := by
  let P := C.comp ((advance hh e).comp I)
  have he (x) (n : ℕ) : I ((P^n) x) = (advance hh e ^ n) (I x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih]
      exact hinv _
  have hp : Extends (I.comp (P.comp C)) := hC.compose ((extends_advance hh e).compose hC)
  refine split_of_kernel (P := P) hj hs hl hn fun x hx h₀ => stable hI hC hp hJ hj x hx ?_
  simp_rw [he]
  exact ha x hx h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
