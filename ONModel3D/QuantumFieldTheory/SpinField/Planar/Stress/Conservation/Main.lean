module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Index

/-! Conservation in every slot of the mixed XY family follows from
reflection positivity, primary covariance, permutation symmetry, off-diagonal
smoothness and the algebraic polarization laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Conservation

open Filter ScalarStressKernel
open scoped ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsSeparated)
open Geometry.Color (kernel kernel_apply labels)
open StressTensor.Conservation (head_eventually)

/-- Equality of the two germs at an arbitrary distinguished insertion.
All remaining positions and colors are fixed. -/
theorem reindex_germ (he : Permutes G) (hg : IsPolarized G)
    {n k m : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {x : Config 2 n} {i : Fin n}
    {p : Config 2 k} {q : Config 2 m} {A : Fin k → Tensor} {c : ℕ → Fin 2}
    (e : Fin (k + 1 + m) ≃ Fin n) (h : IsSeparated (Fin.cons (x i) p) q)
    (hu : ∀ u : Point 2, Function.update x i u ∘ e = Fin.append (Fin.cons u p) q)
    (hD : ∀ D : Tensor, Function.update l i (.inr D) ∘ e = labels c m (Fin.cons D A))
    (D : Tensor) :
    (fun u : Point 2 => G n (Function.update l i (.inr D)) (Function.update x i u))
      =ᶠ[𝓝 (x i)] fun u => kernel hg c (k + 1) m (Fin.cons u p) q (Fin.cons D A) := by
  filter_upwards [head_eventually h] with u hsep
  have hcomp : Function.Injective (Function.update x i u ∘ e) := by
    rw [hu]
    exact hsep
  have hinj : Function.Injective (Function.update x i u) := by
    intro j r hjr
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨r, rfl⟩ := e.surjective r
    exact congrArg e (hcomp hjr)
  rw [kernel_apply hg c hsep, ← hu, ← hD]
  exact (reindex he _ hinj e).symm

/-- Simultaneous conservation for every mixed word, with no assumption
of a lattice stress limit. -/
theorem conserved (hs : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) : G.IsConservedTraceless := by
  intro n l x hx i
  obtain ⟨hlinear, hsymm, htrace⟩ := hg n l x hx i
  refine ⟨hlinear, hsymm, htrace, ?_⟩
  intro b
  obtain ⟨k, m, e, p, q, A, c, hu, hD⟩ := order l x i
  have hsep : IsSeparated (Fin.cons (x i) p) q := by
    unfold IsSeparated
    rw [← hu, Function.update_eq_self]
    exact hx.comp e.injective
  refine Eq.trans (Finset.sum_congr rfl ?_) (first_conserved hs he hr hp hg c k m (x i) p q hsep A b)
  intro j _
  have heq := reindex_germ he hg e hsep hu hD (Matrix.single j b 1)
  exact congrArg (fun L : Point 2 →L[ℝ] ℝ => L (axis j)) heq.fderiv_eq

end Conservation

open scoped ContDiff

/-- Assemble the exact mixed conformal structure from its fields other
than divergence, which follows from the two-point transversality and the
joint reflection pairing. -/
theorem isConformal_of_polarized {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hr : G.IsReflectionPositive) (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) :
    G.IsConformal (fun _ => Δ) :=
  ⟨hs, he, hr, hp, Conservation.conserved hs he hr hp hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
