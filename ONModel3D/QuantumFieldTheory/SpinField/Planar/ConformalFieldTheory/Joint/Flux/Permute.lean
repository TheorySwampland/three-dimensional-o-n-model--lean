module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Dominated
public import UniqueCFT.Conformal.Flow
public import Mathlib.GroupTheory.Perm.Fin

/-! # Reordering the insertions in the local law

The joint family is symmetric at separated positions, so the local law
of one ordering of a word gives the law of all its orderings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical QFTInfra.CFT QFTInfra.Foundation
open Current.Assembly (cons_injective)
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

/-- Distinct positions stay distinct when one of them moves a little. -/
theorem update_near (hx : Function.Injective x) (i : Fin n) :
    ∀ᶠ p in 𝓝 (x i), Function.Injective (Function.update x i p) := by
  have hc : Continuous fun p => Function.update x i p := continuous_const.update i continuous_id
  refine ((UniqueCFT.isOpen_distinct_config n).preimage hc).mem_nhds ?_
  change Function.Injective (Function.update x i (x i))
  rwa [Function.update_eq_self]

/-- Almost every point is separate from finitely many given points. -/
theorem cons_almost (hx : Function.Injective x) :
    ∀ᵐ y : Point 2, Function.Injective (Fin.cons y x : Config 2 (n+1)) := by
  have hn : ∀ᵐ y : Point 2, ∀ i, y ≠ x i := ae_all_iff.mpr fun i => volume.ae_ne _
  filter_upwards [hn] with y hy
  exact cons_injective hx hy

/-- Reorder the tail and keep the head. -/
theorem cons_reorder {V : Type} (π : Equiv.Perm (Fin n)) (v : V) (f : Fin n → V) :
    (Fin.cons v f : Fin (n+1) → V) ∘ Equiv.Perm.decomposeFin.symm (0, π) =
      Fin.cons v (f ∘ π) := by
  funext i
  cases i using Fin.cases <;> simp

theorem charge_permute
    (hp : ∀ n l (x : Config 2 n), Function.Injective x → ∀ π : Equiv.Perm (Fin n),
      G n (l ∘ π) (x ∘ π) = G n l x)
    (l : Fin n → Label) (hx : Function.Injective x) (π : Equiv.Perm (Fin n))
    (g : Generator 2) (f : Point 2 → ℝ) :
    charge G g (l ∘ π) (x ∘ π) f = charge G g l x f := by
  refine integral_congr_ae ?_
  filter_upwards [cons_almost hx] with y hy
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := hp (n+1) (Fin.cons (CurrentStressKernel.tensor a b) l) (Fin.cons y x) hy
    (Equiv.Perm.decomposeFin.symm (0, π))
  rw [cons_reorder, cons_reorder] at h
  rw [h]

theorem response_permute
    (hp : ∀ n l (x : Config 2 n), Function.Injective x → ∀ π : Equiv.Perm (Fin n),
      G n (l ∘ π) (x ∘ π) = G n l x)
    (l : Fin n → Label) (hx : Function.Injective x) (π : Equiv.Perm (Fin n))
    (g : Generator 2) (i : Fin n) :
    response G Δ g (l ∘ π) (x ∘ π) i = response G Δ g l x (π i) := by
  have hu {V : Type} (f : Fin n → V) (v : V) :
      Function.update (f ∘ π) i v = Function.update f (π i) v ∘ π := by
    rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
  have hd : (fun p => G n (l ∘ π) (Function.update (x ∘ π) i p)) =ᶠ[𝓝 (x (π i))]
      fun p => G n l (Function.update x (π i) p) := by
    filter_upwards [update_near hx (π i)] with p hp'
    rw [hu, hp n l _ hp' π]
  simp only [response, Function.comp_apply]
  rw [hd.fderiv_eq, hu, hp n l x hx π, hp n _ x hx π]

/-- The local law does not depend on the order of the insertions. -/
theorem localLaw_permute
    (hp : ∀ n l (x : Config 2 n), Function.Injective x → ∀ π : Equiv.Perm (Fin n),
      G n (l ∘ π) (x ∘ π) = G n l x)
    {n : ℕ} {l : Fin n → Label} (h : LocalLaw G Δ l) (π : Equiv.Perm (Fin n)) :
    LocalLaw G Δ (l ∘ π) := by
  intro x hx g f c hf hc he
  have hy : Function.Injective (x ∘ π.symm) := hx.comp π.symm.injective
  have hs : (x ∘ π.symm) ∘ π = x := by
    funext i
    simp
  have hl := h (x ∘ π.symm) hy g f (c ∘ π.symm) hf hc fun i => he (π.symm i)
  rw [← charge_permute hp l hy π g f, hs] at hl
  rw [hl, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← response_permute hp l hy π g i, hs, Function.comp_apply, Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
