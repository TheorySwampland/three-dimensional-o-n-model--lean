module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Weighted

/-! Weighted time-slit inequality for two open half-path tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open scoped Kronecker Matrix

variable {I J S R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {R' S' Z : Type} {l : ℕ}

/-- The same time positions viewed from the other side of the slit. -/
def relabel (a : R ≃ R') (b : S ≃ S') (l : ℕ) : Chain R S l ≃ Chain R' S' l :=
  a.prodCongr (((Equiv.refl (Fin l)).arrowCongr b).prodCongr a)

variable [Fintype S] [Fintype R] [Fintype Z]

/-- The paired paths can be indexed by the two active face words and the idle labels. -/
theorem marked_product (C : R → Matrix I I ℂ) (D : S → Matrix I I ℂ)
    (E : R' → Matrix J J ℂ) (F : S' → Matrix J J ℂ)
    (A : Matrix (I × J) (I × J) ℂ) (a : R ≃ R') (b : S ≃ S')
    (hC : ∑ i, C i ⊗ₖ E (a i) = A) (hD : ∑ i, D i ⊗ₖ F (b i) = A*A)
    (f : Z ≃ Chain R S l) (g : Z ≃ Chain R' S' l)
    (hfg : ∀ z, g z = relabel a b l (f z))
    (V U : Matrix I I ℂ) (W : Matrix J J ℂ) (t : ℕ) :
    (∑ z, walk C D (mark V U t) (f z) ⊗ₖ walk E F (fun _ => W) (g z)) =
      marked (A*(V ⊗ₖ W)*A) (A*(U ⊗ₖ W)*A) t (l+1) := by
  simp only [hfg]
  have hp := walk_product C D (E ∘ a) (F ∘ b) A hC hD l (mark V U t) (fun _ => W)
  rw [← f.sum_comp] at hp
  refine hp.trans ?_
  unfold marked
  congr 2
  funext i
  unfold mark
  split <;> rfl

open scoped Matrix.Norms.L2Operator

/-- The marked interior appears only in the first norm. The second norm
has no exterior insertion. -/
theorem slit [DecidableEq Z] (C : R → Matrix I I ℂ) (D : S → Matrix I I ℂ)
    (E : R' → Matrix J J ℂ) (F : S' → Matrix J J ℂ)
    (A : Matrix (I × J) (I × J) ℂ) (a : R ≃ R') (b : S ≃ S')
    (hC : ∑ i, C i ⊗ₖ E (a i) = A) (hD : ∑ i, D i ⊗ₖ F (b i) = A*A)
    (f : Z ≃ Chain R S l) (g : Z ≃ Chain R' S' l)
    (hfg : ∀ z, g z = relabel a b l (f z))
    (V U : Matrix I I ℂ) (W : Matrix J J ℂ)
    (K X : Matrix (I × J) (I × J) ℂ) (Y : Matrix J J ℂ)
    (hK : Kᵀ = K) (hc : Commute X ((1 : Matrix I I ℂ) ⊗ₖ Y))
    (h₀ : A*(V ⊗ₖ W)*A = K) (h₁ : A*(U ⊗ₖ W)*A = X*K)
    (h₂ : A*(Uᵀ ⊗ₖ W)*A = (X*K)ᵀ)
    (N : Z → Matrix J J ℂ) (hn : ∀ z, walk E F (fun _ => W) (g z) = N z)
    (hN : ∀ z, (N z)ᴴ = (N z)ᵀ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) (hL : 100*m < L) (hl : l+1 = 2*L)
    (w : Matrix Z Z ℝ) (hw : w.PosDef) (hy : ‖Y‖ ≤ 1) :
    let M := response (fun t z => walk C D (mark V U t) (f z))
      (fun t z => walk C D (mark V Uᵀ t) (f z)) p m L
    ‖trial K X ((1 : Matrix I I ℂ) ⊗ₖ Y) p m L‖ ^ 2 ≤
      ‖paired (w ⊗ₖ w) M‖ * ‖paired w⁻¹ N * (paired w⁻¹ N)ᴴ‖ := by
  intro M
  have h := marked_product C D E F A a b hC hD f g hfg V
  rw [trial_split K X Y hK hc (fun t z => walk C D (mark V U t) (f z))
    (fun t z => walk C D (mark V Uᵀ t) (f z)) N hN p m L hL]
  · exact weighted w hw M N Y hy
  · intro t
    simpa only [h₀,h₁,hl,hn] using h U W t
  · intro t
    simpa only [h₀,h₂,hl,hn] using h Uᵀ W t

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
