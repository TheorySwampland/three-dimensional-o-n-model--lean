module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Primary

/-! Primary covariance for the mixed XY family from a local inversion
limit, with an explicit sufficient condition on normalized magnetic pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open Fixed.Construction

namespace Inversion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}

/-- The local pushforward criterion is necessary and sufficient, including
in the presence of other stress insertions. -/
theorem primary_iff_pushes (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) :
    G.IsPrimary (fun _ => Δ) ↔ Pushes G Δ B := by
  rw [primary_iff_translation_inversion]
  exact ⟨fun h => pushes_of_all_words hs h.2,
    fun hu => ⟨all_translations hk hm he hg hs, all_words hk hm he hg hs hu⟩⟩

/-- Only the spectral angular term and an explicit error on the actual
six image pairs remain to be estimated. -/
theorem primary_of_path (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (ha : Angular G Δ) (hpath : PathEstimate G Δ) : G.IsPrimary (fun _ => Δ) :=
  (primary_iff_pushes hk hm he hg hs).mpr (pushes_of_path hs ha hpath)

/-- An o(h) modulus in center, direction and relative width gives the
required o(h³) error after inversion. -/
theorem primary_of_modulus (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (ha : Angular G Δ) (hmod : Modulus G Δ) : G.IsPrimary (fun _ => Δ) :=
  primary_of_path hk hm he hg hs ha (pathEstimate_of_modulus hmod)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
