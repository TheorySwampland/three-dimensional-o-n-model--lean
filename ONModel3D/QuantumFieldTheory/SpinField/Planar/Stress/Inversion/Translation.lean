module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Step

/-! Point splitting transports translation covariance of the magnetic
kernel to the full mixed family without a lattice-limit hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Splitting (symmetricPart symmetricPart_symm head_symmetric_of_polarized)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor}

def Translates (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2 ⊕ Tensor) : Prop :=
  ∀ y : Config 2 n, Function.Injective y → ∀ b : Point 2, G n l (fun i => y i + b) = G n l y

private theorem spin_translate (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (n : ℕ) (c : Fin n → Fin 2) : Translates G (.inl ∘ c) := by
  intro x hx b
  have ht : Function.Injective (fun i => x i + b) := fun _ _ he => hx (add_right_cancel he)
  rw [hm _ _ _ ht, hm _ _ _ hx]
  simpa only [Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul] using
    (hk n c x hx).1 1 b 1 (by simp) one_pos

private theorem endpoint_translate (x b u : Point 2) (y : Config 2 n) :
    (fun i : Fin (n + 2) => (Fin.cons (x + u) (Fin.cons (x - u) y) : Config 2 (n + 2)) i + b) =
      Fin.cons (x + b + u) (Fin.cons (x + b - u) fun i => y i + b) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; abel
  | succ i =>
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_succ, Fin.cons_zero]; abel
    | succ i => simp

theorem split_translate
    (ih : ∀ i : Fin 2, Translates G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (x b : Point 2) (y : Config 2 n) (hx : Function.Injective (Fin.cons x y))
    (A : Tensor) (Δ B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), splitStress G Δ B h A (x + b) l (fun i => y i + b) =
      splitStress G Δ B h A x l y := by
  filter_upwards [Splitting.eventually_injective hx] with h hd
  unfold splitStress
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := ih i _ (hd k s) b
  rw [endpoint_translate] at he
  exact he

private theorem tensor_translate (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (A : Tensor) (ih : ∀ i : Fin 2, Translates G (Fin.cons (.inl i) (Fin.cons (.inl i) l))) :
    Translates G (Fin.cons (.inr A) l) := by
  intro z hz b
  let x := z 0
  let y := Fin.tail z
  have hy : Function.Injective (Fin.cons x y) := by
    simpa only [x, y, Fin.cons_self_tail] using hz
  have ht : (fun i => z i + b) = Fin.cons (x + b) (fun i => y i + b) := by
    funext i
    cases i using Fin.cases <;> simp [x, y, Fin.tail]
  have ht' : Function.Injective (Fin.cons (x + b) (fun i => y i + b)) := by
    rw [← ht]
    exact fun _ _ he => hz (add_right_cancel he)
  rw [ht, show z = Fin.cons x y from (Fin.cons_self_tail z).symm,
    ← head_symmetric_of_polarized hg ht', ← head_symmetric_of_polarized hg hy]
  exact tendsto_nhds_unique
    ((hs _ l _ _ ht' _ (symmetricPart_symm A)).congr'
      (split_translate ih x b y hy (symmetricPart A) Δ B))
    (hs _ l _ _ hy _ (symmetricPart_symm A))

theorem all_translations (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l := by
  refine Splitting.induction (fun _ l => Translates G l) (spin_translate hk hm)
    ?_ (fun _ _ A => tensor_translate hg hs A)
  intro n l π ih x hx b
  have ht : Function.Injective (fun i => x i + b) := fun _ _ hu => hx (add_right_cancel hu)
  rw [← he n l x hx π, ← he n l _ ht π]
  exact ih _ (hx.comp π.injective) b

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
