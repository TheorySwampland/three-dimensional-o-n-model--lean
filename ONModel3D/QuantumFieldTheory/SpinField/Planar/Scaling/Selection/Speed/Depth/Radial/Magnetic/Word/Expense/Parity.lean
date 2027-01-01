module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action

/-! The directional word coefficients on a moving window are unchanged by simultaneous reversal of both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Filter Finset PowerSeries WordJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {m j k s : ℕ} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {N : ℕ → ℕ}

def Parity (l : Filter ℕ) (N : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (U : ℤ → Expansion ℕ A X) : Prop :=
  ∀ k B : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ w : ↥S → A, ∀ x, ‖x‖ ≤ 1 →
      U (-(j:ℤ)) S (β halfTurn ∘ w) s k (fun _ => x) =
      U (-(j:ℤ)) S w s k (fun _ => x)

def reverses (a : Equiv.Perm A) (U : ℤ → Expansion ℕ A X) (s j k : ℕ) (S : Finset Site)
    (x : X) : Prop :=
  ∀ w : ↥S → A,
    U (-(j:ℤ)) S (a ∘ w) s k (fun _ => x) = U (-(j:ℤ)) S w s k (fun _ => x)

def flip (a : Equiv.Perm A) (I : Type) : Equiv.Perm (I → A) :=
  Equiv.arrowCongr (Equiv.refl I) a

omit [Fintype A] in
theorem flip_apply (a : Equiv.Perm A) {I : Type} (w : I → A) :
    flip a I w = a ∘ w := rfl

theorem reverses.test {a : Equiv.Perm A} {x : X} (h : reverses a U s j k S x)
    (f : (↥S → A) → ℝ) :
    coeff k (Profile.test U s (-(j:ℤ)) (fun w => f (a ∘ w)) x) =
    coeff k (Profile.test U s (-(j:ℤ)) f x) := by
  simp only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk]
  refine Fintype.sum_equiv (flip a ↥S) _ _ fun w => ?_
  rw [flip_apply,h w]

omit [Fintype A] in
theorem Parity.finite (h : Parity l N β U) (k B : ℕ) :
    ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
      ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ k,
        reverses (β halfTurn) U s j i S x := by
  choose d hd using fun i => h i B
  refine ⟨(range (k+1)).sup d,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr fun i _ => hd i]
    with s hs j hj S hS x hx i hi w
  have hi' := mem_range.mpr (Nat.lt_succ_of_le hi)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact hs i hi' j (mem_Icc.mpr ⟨(le_sup hi').trans h₁,h₂⟩) S hS w x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
