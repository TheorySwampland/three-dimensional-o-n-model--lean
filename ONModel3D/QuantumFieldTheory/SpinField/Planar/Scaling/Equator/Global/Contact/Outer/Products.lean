module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Gram
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Compress a family of products on a single ultrafilter selected
inside any frequently occurring event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open PulseWord.Algebra

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H} {Ω : H}

theorem Products.of_record (hΩ : ‖Ω‖ = 1)
    {E : Ultrafilter ι → Type*}
    [∀ U, NormedAddCommGroup (E U)] [∀ U, InnerProductSpace ℂ (E U)]
    (h : ∀ (U : Ultrafilter ι), (U : Filter ι) ≤ l → ∀ (n : ℕ) (L : ℝ), 0 ≤ L →
      ∀ (X : ∀ i, Fin n → Matrix (I i) (I i) ℝ)
        (Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ),
      (∀ i j, ‖X i j‖ ≤ L) → (∀ i j, ‖Y i j‖ ≤ L) →
        Nonempty (Record U ρ Ω A B X Y (E U))) :
    Products l ρ (resolvent Ω A B) := by
  classical
  intro t ht n L hL ε hε
  let bad (i : ι) := ∃ (x : Fin n → Matrix (I i) (I i) ℝ)
      (y : Fin n → Matrix (J i) (J i) ℝ),
    (∀ j, ‖x j‖ ≤ L) ∧ (∀ j, ‖y j‖ ≤ L) ∧
      ¬objective (ρ i) (product (ρ i)) t (pack x y) ≤ resolvent Ω A B t + ε
  suffices hgood : ∀ᶠ i in l, ¬bad i from
    hgood.mono fun _ hbad x y hx hy => Classical.byContradiction fun hn => hbad ⟨x,y,hx,hy,hn⟩
  by_contra hn
  have hc : ∃ᶠ i in l, bad i := (not_eventually.mp hn).mono fun _ h => not_not.mp h
  have : (l ⊓ 𝓟 {i | bad i}).NeBot := frequently_iff_neBot.mp hc
  let U := Ultrafilter.of (l ⊓ 𝓟 {i | bad i})
  have hu : (U : Filter ι) ≤ l ⊓ 𝓟 {i | bad i} := Ultrafilter.of_le _
  have hb : ∀ᶠ i in U, bad i := le_principal_iff.mp (hu.trans inf_le_right)
  have ex (i : ι) : ∃ (x : Fin n → Matrix (I i) (I i) ℝ)
      (y : Fin n → Matrix (J i) (J i) ℝ),
      (∀ j, ‖x j‖ ≤ L) ∧ (∀ j, ‖y j‖ ≤ L) ∧
      (bad i → ¬objective (ρ i) (product (ρ i)) t (pack x y) ≤ resolvent Ω A B t + ε) := by
    by_cases hi : bad i
    · obtain ⟨x,y,hx,hy,hn'⟩ := hi
      exact ⟨x,y,hx,hy,fun _ => hn'⟩
    exact ⟨fun _ => 0,fun _ => 0,fun _ => by simpa using hL,
      fun _ => by simpa using hL,fun h' => False.elim (hi h')⟩
  choose X Y hX hY ha using ex
  obtain ⟨c⟩ := h U (hu.trans inf_le_left) n L hL X Y hX hY
  obtain ⟨i,hi,hc'⟩ := (hb.and (c.upper hΩ ht hε)).exists
  exact ha i hi hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
