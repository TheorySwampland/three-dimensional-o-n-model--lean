module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Index
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Color
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Packet

/-! Transfer similarity and inversion between a colored word and the
multilinear kernel ordered by species. Magnetic positions keep their
original independent labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Geometry.Color (labels kernel kernel_apply kernel_traceless)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsSeparated)
open StressTensor.Primary (move move_injective separated_map rotated jac head)
open UniqueCFT.Kelvin (inv inv_bijective)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n k m : ℕ}

theorem count_labels (c : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor) : count (labels c m A) = k := by
  simp [count, labels, Fin.sum_univ_add]

theorem count_reindex (l : Fin n → Fin 2 ⊕ Tensor) (e : Fin m ≃ Fin n) :
    count (l ∘ e) = count l :=
  Equiv.sum_comp e (fun i => (l i).elim (fun _ => 0) (fun _ => 1) : Fin n → ℕ)

theorem append_map (f : Point 2 → Point 2) (x : Config 2 k) (y : Config 2 m) :
    Fin.append (f ∘ x) (f ∘ y) = f ∘ Fin.append x y :=
  Geometry.Color.append_map f x y

theorem labels_move (c : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor) (Q : Tensor) :
    labels c m (QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.transform Q ∘ A) =
      transform Q ∘ labels c m A :=
  Geometry.Color.labels_transform c m A Q

theorem labels_rotate (c : ℕ → Fin 2) (A : Fin k → Tensor)
    (x : Config 2 k) (y : Config 2 m) :
    labels c m (rotated x A) = reflected (labels c m A) (Fin.append x y) :=
  Geometry.Color.labels_inversion c A x y

theorem factor_labels (Δ : ℝ) (c : ℕ → Fin 2) (A : Fin k → Tensor)
    (x : Config 2 k) (y : Config 2 m) :
    factor Δ (labels c m A) (Fin.append x y) = jac Δ x y := by
  rw [factor, Fin.prod_univ_add]
  norm_num [labels, dimension]
  rfl

theorem scaling_labels (Δ : ℝ) (c : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor) (r : ℝ) :
    scaling Δ (labels c m A) r = StressTensor.Primary.factor Δ k m r := by
  rw [scaling, Fin.sum_univ_add, StressTensor.Primary.factor]
  simp [labels, dimension]
  ring_nf

theorem kernel_similar_local (hg : IsPolarized G)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Similar G Δ l)
    (c : ℕ → Fin 2) :
    StressTensor.Primary.Similar Δ (kernel hg c) k := by
  intro m x y hx A Q b r hQ hr
  have hm := separated_map hx (move_injective hQ b hr)
  rw [kernel_apply hg c hm, kernel_apply hg c hx, labels_move, append_map,
    ← scaling_labels Δ c m A r]
  exact hS _ _ (count_labels c m A) _ hx Q b r hQ hr

theorem kernel_similar (hg : IsPolarized G)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l) (c : ℕ → Fin 2) (k : ℕ) :
    StressTensor.Primary.Similar Δ (kernel hg c) k :=
  kernel_similar_local hg (fun _ _ _ => hS _ _) c

theorem head_eq (hg : IsPolarized G) (c : ℕ → Fin 2) {p : Point 2}
    {x : Config 2 k} {y : Config 2 m} (h : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) (D : Tensor) :
    head (kernel hg c) x y A p D =
      G (k + m + 1) (Fin.cons (.inr D) (labels c m A)) (Fin.cons p (Fin.append x y)) := by
  rw [head, kernel_apply hg c h, Conservation.labels_cons, Fin.append_cons,
    Conservation.cast_kernel G]

theorem cons_injective {p : Point 2} {x : Config 2 k} {y : Config 2 m}
    (h : IsSeparated (Fin.cons p x) y) :
    Function.Injective (Fin.cons p (Fin.append x y)) := by
  obtain ⟨hs, hx, hy⟩ := StressTensor.Conservation.head_separated_iff.mp h
  refine Fin.cons_injective_iff.mpr ⟨?_, hs⟩
  rintro ⟨i, hi⟩
  cases i using Fin.addCases with
  | left i => exact hx i (by simpa only [Fin.append_left] using hi)
  | right i => exact hy i (by simpa only [Fin.append_right] using hi)

theorem count_reflected (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) :
    count (reflected l x) = count l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : l i <;> simp [reflected, h, transform]

theorem kernel_axial_local (hg : IsPolarized G) (hr : Regular G)
    (hs : HasPointSplitting G Δ B) (ha : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n),
      count l = k → AngularOn G Δ l y)
    (hm : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), count l = k → SmallOn G Δ l y)
    (ih : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l) (c : ℕ → Fin 2) :
    StressTensor.Primary.Axial Δ (kernel hg c) k := by
  intro m x y p h hp hx hy A e he hor
  have h0 : ∀ i, Fin.append x y i ≠ 0 := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hx i
    | right i => simpa only [Fin.append_right] using hy i
  have hi (i : Fin 2) :
      Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) (labels c m A))) :=
    ih _ _ (by rw [count_pair, count_labels])
  have he' : radius e = 1 := he
  have hl : count (reflected (labels c m A) (Fin.append x y)) = k := by
    rw [count_reflected, count_labels]
  have hax := axial_local hi hg hr hs (ha _ _ _ (count_labels c m A))
    (ha _ _ _ hl) (hm _ _ _ hl) (cons_injective h) hp h0 he' hor
  rw [factor_labels] at hax
  have h' : IsSeparated (Fin.cons (inv p) (inv ∘ x)) (inv ∘ y) :=
    StressTensor.Conservation.head_invert h
  rw [head_eq hg c h', head_eq hg c h, append_map, labels_rotate]
  exact hax

theorem kernel_axial_on (hg : IsPolarized G) (hr : Regular G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) (hm : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), count l = k → SmallOn G Δ l y)
    (ih : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l) (c : ℕ → Fin 2) :
    StressTensor.Primary.Axial Δ (kernel hg c) k :=
  kernel_axial_local hg hr hs (fun _ _ _ _ => ha _ _ _) hm ih c

theorem kernel_axial (hg : IsPolarized G) (hr : Regular G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) (hm : Small G Δ)
    (ih : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l) (c : ℕ → Fin 2) :
    StressTensor.Primary.Axial Δ (kernel hg c) k :=
  kernel_axial_on hg hr hs ha (fun _ _ _ _ => hm _ _ _) ih c

theorem inverts_ordered (hg : IsPolarized G) (c : ℕ → Fin 2)
    (hi : StressTensor.Primary.Inverts Δ (kernel hg c) k)
    (A : Fin k → Tensor) (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (h0 : ∀ i, Fin.append x y i ≠ 0) :
    G (k + m) (reflected (labels c m A) (Fin.append x y)) (inversion ∘ Fin.append x y) =
      factor Δ (labels c m A) (Fin.append x y) * G (k + m) (labels c m A) (Fin.append x y) := by
  have hx (i : Fin k) : x i ≠ 0 := by simpa only [Fin.append_left] using h0 (Fin.castAdd m i)
  have hy (i : Fin m) : y i ≠ 0 := by simpa only [Fin.append_right] using h0 (Fin.natAdd k i)
  have h := hi x y hs A hx hy
  have hd := separated_map hs UniqueCFT.Kelvin.inv_bijective.1
  rw [kernel_apply hg c hd, kernel_apply hg c hs, append_map, labels_rotate] at h
  rw [factor_labels]
  exact h

private theorem reindex_at (he : Conservation.Permutes G)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (hx : Function.Injective x)
    (e : Fin m ≃ Fin n)
    (h : G m (reflected (l ∘ e) (x ∘ e)) (inversion ∘ (x ∘ e)) =
      factor Δ (l ∘ e) (x ∘ e) * G m (l ∘ e) (x ∘ e)) :
    G n (reflected l x) (inversion ∘ x) = factor Δ l x * G n l x := by
  have hi : Function.Injective (inversion ∘ x) :=
    (show Function.Injective (inversion (d := 2)) from UniqueCFT.Kelvin.inv_bijective.1).comp hx
  have hf : factor Δ (l ∘ e) (x ∘ e) = factor Δ l x :=
    Equiv.prod_comp e (fun i => radius (x i) ^ (2 * dimension (fun _ => Δ) (l i)))
  rw [← Conservation.reindex he _ hi e, ← Conservation.reindex he l hx e, ← hf]
  exact h

theorem inverts_succ (hg : IsPolarized G) (he : Conservation.Permutes G)
    (hi : ∀ c, StressTensor.Primary.Inverts Δ (kernel hg c) (k + 1))
    (l : Fin n → Fin 2 ⊕ Tensor) (hl : count l = k + 1) :
    Inverts G Δ l := by
  intro x hx hx0
  have hsome : ∃ i A, l i = .inr A := by
    by_contra! h
    have hz (i : Fin n) : (l i).elim (fun _ => (0 : ℕ)) (fun _ => 1) = 0 := by
      cases htag : l i with
      | inl j => rfl
      | inr A => exact (h i A htag).elim
    simp [count, hz] at hl
  obtain ⟨i, D, hD⟩ := hsome
  obtain ⟨k', m, e, p, q, A, c, hx', hl'⟩ := Conservation.order l x i
  have hl₁ := hl' D
  rw [← hD, Function.update_eq_self] at hl₁
  have hx₁ := hx' (x i)
  rw [Function.update_eq_self] at hx₁
  have hk : k' = k := by
    have hcount := count_reindex l e
    rw [hl₁, count_labels, hl] at hcount
    omega
  subst k'
  apply reindex_at he l x hx e
  have hd := hx.comp e.injective
  have hn : ∀ d, (x ∘ e) d ≠ 0 := fun d => hx0 (e d)
  rw [hx₁] at hd hn
  rw [hl₁, hx₁]
  exact inverts_ordered hg c (hi c) _ _ _ hd hn

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
