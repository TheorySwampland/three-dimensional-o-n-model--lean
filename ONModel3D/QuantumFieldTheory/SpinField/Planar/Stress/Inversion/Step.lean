module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pairing
import UniqueCFT.Conformal.Kelvin.Test

/-! A single local inversion limit propagates through arbitrary mixed
words by splitting the leading stress into a magnetic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix ScalarStressKernel

open Splitting (symmetricPart symmetricPart_symm head_symmetric_of_polarized)

variable {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n} {x : Point 2}
    {Δ B : ℝ} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}

/-- The local point-split insertion pushed through inversion. The
spectator list may itself contain stress tensors. -/
def Pushes (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → x ≠ 0 → (∀ i, y i ≠ 0) →
    ∀ A : Tensor, A.IsSymm →
      Tendsto (fun h => charge Δ B * moved (pair G Δ (reflected l y) (inversion ∘ y)) x A h)
        (𝓝[>] 0) (𝓝 (G (n + 1)
          (Fin.cons (.inr (reflection x * A * (reflection x).transpose)) (reflected l y))
          (Fin.cons (inversion x) (inversion ∘ y))))

def PathEstimate (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → x ≠ 0 → (∀ i, y i ≠ 0) →
    ∀ u, radius u = 1 → Along (pair G Δ (reflected l y) (inversion ∘ y)) x u

theorem injective_inversion (hx : Function.Injective (Fin.cons x y)) :
    Function.Injective (Fin.cons (inversion x) (inversion ∘ y)) := by
  rw [← Fin.comp_cons]
  exact (show Function.Injective (inversion (d := 2)) from UniqueCFT.Kelvin.inv_bijective.1).comp hx

theorem pathEstimate_of_modulus (hm : Modulus G Δ) : PathEstimate G Δ := by
  intro n l y x hx hx0 _ u hu
  exact along_of_modulus hx0 hu (hm n _ _ _ (injective_inversion hx))

theorem pushes_of_path (hs : HasPointSplitting G Δ B) (ha : Angular G Δ)
    (he : PathEstimate G Δ) : Pushes G Δ B := by
  intro n l y x hx hx0 hy A hA
  exact moved_limit hs hx hx0 hA (ha _ _ _ _ (injective_inversion hx)) (he _ _ _ _ hx hx0 hy)

theorem symmetric_transform (Q A : Tensor) :
    symmetricPart (Q * A * Q.transpose) = Q * symmetricPart A * Q.transpose := by
  simp only [symmetricPart, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem head_law (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (hm : Pushes G Δ B) (A : Tensor)
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy : ∀ i, y i ≠ 0) :
    G (n + 1) (Fin.cons (.inr (reflection x * A * (reflection x).transpose)) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)) =
      radius x ^ 6 * factor Δ l y * G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) := by
  rw [← head_symmetric_of_polarized hg (injective_inversion hx), symmetric_transform,
    ← head_symmetric_of_polarized hg hx]
  exact tendsto_nhds_unique (hm _ _ _ _ hx hx0 hy _ (symmetricPart_symm A))
    (((hs _ l y x hx _ (symmetricPart_symm A)).const_mul _).congr'
      ((moved_pair ih hx hx0 hy (symmetricPart A) B).mono fun _ he => he.symm))

theorem spin_law (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (n : ℕ) (l : Fin n → Fin 2) : Inverts G Δ (.inl ∘ l) := by
  intro x hx hx0
  have hi : Function.Injective (inversion ∘ x) :=
    (show Function.Injective (inversion (d := 2)) from UniqueCFT.Kelvin.inv_bijective.1).comp hx
  change G n (.inl ∘ l) (inversion ∘ x) = _
  rw [hm n l _ hi, hm n l _ hx]
  exact (hk n l x hx).2 hx0

theorem permute_law (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (π : Equiv.Perm (Fin n)) (ih : Inverts G Δ (l ∘ π)) : Inverts G Δ l := by
  intro x hx hx0
  have hi : Function.Injective (inversion ∘ x) :=
    (show Function.Injective (inversion (d := 2)) from UniqueCFT.Kelvin.inv_bijective.1).comp hx
  have hf : factor Δ (l ∘ π) (x ∘ π) = factor Δ l x :=
    Equiv.prod_comp π (fun i => radius (x i) ^ (2 * dimension (fun _ => Δ) (l i)))
  rw [← he _ (reflected l x) _ hi π, ← he _ l _ hx π, ← hf]
  exact ih _ (hx.comp π.injective) (fun i => hx0 (π i))

theorem tensor_law (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (hm : Pushes G Δ B) (A : Tensor)
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l))) :
    Inverts G Δ (Fin.cons (.inr A) l) := by
  intro z hz hz0
  rw [← Fin.cons_self_tail z] at hz ⊢
  rw [factor_tensor, reflected_cons, Fin.comp_cons]
  exact head_law hg hs hm A ih hz (hz0 0) (fun i => hz0 i.succ)

/-- The only magnetic input is the inversion identity of the prescribed
kernel. Assumptions concerning more than one stress are unnecessary in
the induction step. -/
theorem all_words (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) (hu : Pushes G Δ B) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Inverts G Δ l :=
  Splitting.induction (fun _ l => Inverts G Δ l) (spin_law hk hm)
    (fun _ _ π => permute_law he π) (fun _ _ A => tensor_law hg hs hu A)

theorem pushes_of_all_words (hs : HasPointSplitting G Δ B)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Inverts G Δ l) : Pushes G Δ B := by
  intro n l y x hx hx0 hy A hA
  have hn : ∀ i, (Fin.cons x y : Config 2 (n + 1)) i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx0
    | succ i => exact hy i
  have hl := hi _ (Fin.cons (.inr A) l) _ hx hn
  rw [reflected_cons, Fin.comp_cons, factor_tensor] at hl
  have hlim := ((hs n l y x hx A hA).const_mul (radius x ^ 6 * factor Δ l y)).congr'
    ((moved_pair (G := G) (Δ := Δ) (l := l) (fun _ => hi _ _) hx hx0 hy A B).mono fun _ h => h.symm)
  rw [← hl] at hlim
  exact hlim

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
