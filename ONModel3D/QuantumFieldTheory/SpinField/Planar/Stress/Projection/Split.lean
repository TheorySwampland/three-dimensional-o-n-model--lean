module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Polarized

/-!
# Induction on the number of stress insertions

The list gets longer at each point split, while the number of tensor
labels drops by one. Every small enough split has distinct endpoints and
avoids the finitely many spectator points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

namespace Splitting

private def count {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) : ℕ :=
  ∑ i, (l i).elim (fun _ => 0) (fun _ => 1)

private theorem count_permute {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (π : Equiv.Perm (Fin n)) :
    count (l ∘ π) = count l :=
  Equiv.sum_comp π (fun i => (l i).elim (fun _ => 0) (fun _ => 1) : Fin n → ℕ)

private theorem count_spin {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin 2) :
    count (Fin.cons (.inl i) l) = count l := by
  simp [count, Fin.sum_univ_succ]

private theorem count_tensor {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    count (Fin.cons (.inr A) l) = 1 + count l := by
  simp [count, Fin.sum_univ_succ]

/-- Induction suitable for properties of mixed kernels at separated points. -/
theorem induction (P : ∀ n : ℕ, (Fin n → Fin 2 ⊕ Tensor) → Prop)
    (spin : ∀ n (l : Fin n → Fin 2), P n (.inl ∘ l))
    (perm : ∀ n l (π : Equiv.Perm (Fin n)), P n (l ∘ π) → P n l)
    (split : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor),
      (∀ i : Fin 2, P (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))) →
        P (n + 1) (Fin.cons (.inr A) l)) :
    ∀ n l, P n l := by
  intro n l
  induction d : count l using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases ht : ∃ i A, l i = .inr A
    · obtain ⟨i, A, hi⟩ := ht
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        let π := Equiv.swap 0 i
        let r := Fin.tail (l ∘ π)
        have he : l ∘ π = Fin.cons (.inr A) r := by
          have h0 : (l ∘ π) 0 = .inr A := by simp [π, hi]
          rw [← h0]
          exact (Fin.cons_self_tail _).symm
        apply perm _ l π
        rw [he]
        apply split
        intro j
        have hd := count_permute l π
        rw [he, count_tensor, d] at hd
        apply ih (count r) (by omega)
        rw [count_spin, count_spin]
    · have hs (i : Fin n) : ∃ j, l i = .inl j := by
        cases he : l i with
        | inl j => exact ⟨j, rfl⟩
        | inr A => exact (ht ⟨i, A, he⟩).elim
      choose u hu using hs
      rw [show l = .inl ∘ u from funext hu]
      exact spin n u

variable {n : ℕ} {x : Point 2} {y : Config 2 n}

/-- One common punctured neighborhood works for all six directions. -/
theorem eventually_injective (hx : Function.Injective (Fin.cons x y)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k : Fin 3, ∀ s : Bool,
      Function.Injective (Fin.cons (x + h • faceDirection k s)
        (Fin.cons (x - h • faceDirection k s) y)) := by
  obtain ⟨hxy, hy⟩ := Fin.cons_injective_iff.mp hx
  have ho : (Set.range y)ᶜ ∈ 𝓝 x := (Set.finite_range y).isClosed.isOpen_compl.mem_nhds hxy
  refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
  have ht : Tendsto (fun h : ℝ => h • faceDirection k s) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using h0.smul_const (faceDirection k s)
  have hp := ht.const_add x
  have hm := ht.const_sub x
  rw [add_zero] at hp
  rw [sub_zero] at hm
  filter_upwards [self_mem_nhdsWithin, hp ho, hm ho] with h hh ha hb
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨hb, hy⟩⟩
  rintro ⟨i, hi⟩
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, sub_eq_add_neg] at hi
    exact smul_ne_zero (show 0 < h from hh).ne' (faceDirection_ne_zero k s)
      (neg_eq_self.mp (add_left_cancel hi))
  | succ j =>
    rw [Fin.cons_succ] at hi
    exact ha ⟨j, hi⟩

/-- The point splitting is defined on the symmetric part of the test. -/
def symmetricPart (A : Tensor) : Tensor := (1 / 2 : ℝ) • (A + A.transpose)

theorem symmetricPart_symm (A : Tensor) : (symmetricPart A).IsSymm := by
  simp only [Matrix.IsSymm, symmetricPart, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

theorem head_symmetric_of_polarized {G : ScalarStressKernel 2 (Fin 2)} (hg : IsPolarized G)
    (hx : Function.Injective (Fin.cons x y)) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    G (n + 1) (Fin.cons (.inr (symmetricPart A)) l) (Fin.cons x y) =
      G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) := by
  have hp := hg (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) hx 0
  simp only [Fin.cons_zero, Fin.update_cons_zero] at hp
  let F := fun D : Tensor => G (n + 1) (Fin.cons (.inr D) l) (Fin.cons x y)
  have hf : IsLinearMap ℝ F := hp.1
  have he : F A.transpose = F A := hp.2.1 A
  change F (symmetricPart A) = F A
  rw [symmetricPart, hf.map_smul, hf.map_add, he, smul_eq_mul]
  ring

theorem head_symmetric {G : ScalarStressKernel 2 (Fin 2)} (hg : G.IsConservedTraceless)
    (hx : Function.Injective (Fin.cons x y)) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    G (n + 1) (Fin.cons (.inr (symmetricPart A)) l) (Fin.cons x y) =
      G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) :=
  head_symmetric_of_polarized (isPolarized_of_conserved hg) hx l A

theorem tendsto_head {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (hg : G.IsConservedTraceless) (hs : HasPointSplitting G Δ B)
    (hx : Function.Injective (Fin.cons x y)) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    Tendsto (fun h => splitStress G Δ B h (symmetricPart A) x l y) (𝓝[>] 0)
      (𝓝 (G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y))) := by
  rw [← head_symmetric hg hx l A]
  exact hs _ _ _ _ hx _ (symmetricPart_symm A)

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
