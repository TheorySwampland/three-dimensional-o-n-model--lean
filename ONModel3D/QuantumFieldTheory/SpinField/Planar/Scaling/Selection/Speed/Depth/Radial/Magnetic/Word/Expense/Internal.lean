module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Parity

/-! Keep every internal signed permutation for the one-charge projection and the comparison of different colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Filter Finset Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {N : ℕ → ℕ}

def Internal (l : Filter ℕ) (N : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (U : ℤ → Expansion ℕ A X) : Prop :=
  ∀ k B : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ a : Group3, a.1 = 1 →
      ∀ w : ↥S → A, ∀ x, ‖x‖ ≤ 1 →
        U (-(j:ℤ)) S (β a ∘ w) s k (fun _ => x) =
          U (-(j:ℤ)) S w s k (fun _ => x)

theorem Internal.parity (h : Internal l N β U) : Parity l N β U := by
  intro k B
  obtain ⟨d,hd⟩ := h k B
  exact ⟨d,hd.mono fun s hs j hj S hS => hs j hj S hS halfTurn rfl⟩

theorem Internal.finite (h : Internal l N β U) (k B : ℕ) :
    ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
      ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ a : Group3, a.1 = 1 →
        ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ k, reverses (β a) U s j i S x := by
  choose d hd using fun i => h i B
  refine ⟨(range (k+1)).sup d,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr fun i _ => hd i]
    with s hs j hj S hS a ha x hx i hi w
  have hi' := mem_range.mpr (Nat.lt_succ_of_le hi)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact hs i hi' j (mem_Icc.mpr ⟨(le_sup hi').trans h₁,h₂⟩) S hS a ha w x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
