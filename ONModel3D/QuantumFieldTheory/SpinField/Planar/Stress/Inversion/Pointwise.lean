module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Color

/-! Mixed inversion from a pointwise small connected pair and angular
fusion. There is no regularity requirement on the collision remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Geometry.Color (kernel kernel_traceless)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}

private theorem zero_spin {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} (h : count l = 0) :
    ∃ c : Fin n → Fin 2, l = .inl ∘ c := by
  have hz : ∀ i, (l i).elim (fun _ => (0 : ℕ)) (fun _ => 1) = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (Finset.mem_univ _)
  have he (i : Fin n) : ∃ j, l i = .inl j := by
    cases htag : l i with
    | inl j => exact ⟨j, rfl⟩
    | inr A =>
      have hi := hz i
      rw [htag] at hi
      contradiction
  choose c hc using he
  exact ⟨c, funext hc⟩

theorem inverts_induction (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hr : Regular G) (he : Conservation.Permutes G) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) (hz : ∀ k : ℕ,
      (∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l) →
      ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), count l = k → SmallOn G Δ l y) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Inverts G Δ l := by
  have hS := all_similarities hk hm he hg hs ha
  have ht (k : ℕ) : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l := by
    induction k with
    | zero =>
      intro n l hl
      obtain ⟨c, rfl⟩ := zero_spin hl
      exact spin_law hk hm n c
    | succ k ih =>
      have hi (c : ℕ → Fin 2) : StressTensor.Primary.Inverts Δ (kernel hg c) (k + 1) :=
        StressTensor.Primary.inverts_of_axial (kernel_traceless hg c) (kernel_similar hg hS c _)
          (kernel_axial_on hg hr hs ha (hz k ih) ih c)
      exact fun n l => inverts_succ hg he hi l
  exact fun n l => ht (count l) n l rfl

theorem all_inversions (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hr : Regular G) (he : Conservation.Permutes G) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) (hz : Small G Δ) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Inverts G Δ l := by
  exact inverts_induction hk hm hr he hg hs ha (fun _ _ _ _ _ _ => hz _ _ _)

/-- The o(h) estimate is pointwise even in the orientation. No change of
center, difference estimate or exponent for the remainder is required. -/
theorem primary_of_small (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hr : Regular G) (he : Conservation.Permutes G) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) (hz : Small G Δ) :
    G.IsPrimary (fun _ => Δ) := by
  have hS := all_similarities hk hm he hg hs ha
  have hi := all_inversions hk hm hr he hg hs ha hz
  intro n l x hx
  exact ⟨hS n l x hx, hi n l x hx⟩

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
