module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Step
public import StressTensor.Primary.Similarity

/-! Similarity covariance from angular pair limits. The magnetic pair and
the test frame transform simultaneously, so no estimate in a moving
direction enters this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open StressTensor.Primary (move move_injective)
open Splitting (symmetricPart symmetricPart_symm head_symmetric_of_polarized)

variable {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}
    {x u b : Point 2} {h r Δ B : ℝ} {Q : Tensor}
    {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}

/-- Count stress slots without counting magnetic labels. -/
def count (l : Fin n → Fin 2 ⊕ Tensor) : ℕ := ∑ i, (l i).elim (fun _ => 0) (fun _ => 1)

theorem count_pair (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin 2) :
    count (Fin.cons (.inl i) (Fin.cons (.inl i) l)) = count l := by
  simp [count, Fin.sum_univ_succ]

theorem count_transform (Q : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    count (transform Q ∘ l) = count l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : l i <;> simp [h, transform]

def scaling (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (r : ℝ) : ℝ :=
  r ^ (-(∑ i, dimension (fun _ => Δ) (l i)))

def Similar (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) : Prop :=
  ∀ y : Config 2 n, Function.Injective y → ∀ (Q : Tensor) (b : Point 2) (r : ℝ),
    Q.transpose * Q = 1 → 0 < r →
    G n (transform Q ∘ l) (move Q b r ∘ y) = scaling Δ l r * G n l y

theorem scaling_spin_pair (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin 2) (hr : 0 < r) :
    scaling Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)) r = scaling Δ l r / r ^ (2 * Δ) := by
  simp only [scaling, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dimension]
  rw [← Real.rpow_sub hr]
  congr 1
  ring

theorem scaling_head (Δ : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) (hr : 0 < r) :
    scaling Δ (Fin.cons (.inr A) l) r = scaling Δ l r / r ^ 3 := by
  simp only [scaling, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dimension]
  rw [← Real.rpow_natCast, ← Real.rpow_sub hr]
  congr 1
  push_cast
  ring

theorem similar_pair
    (ih : ∀ i : Fin 2, Similar G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hh : 0 < h) (hQ : Q.transpose * Q = 1) (b : Point 2) (hr : 0 < r)
    (hd : Function.Injective (Fin.cons (x + h • u) (Fin.cons (x - h • u) y))) :
    pair G Δ (transform Q ∘ l) (move Q b r ∘ y) (move Q b r x) (Q *ᵥ u) (r * h) =
      scaling Δ l r * pair G Δ l y x u h := by
  have hp : move Q b r (x + h • u) = move Q b r x + (r * h) • (Q *ᵥ u) := by
    rw [move, move, mulVec_add, mulVec_smul, smul_add, smul_smul, add_right_comm]
  have hm : move Q b r (x - h • u) = move Q b r x - (r * h) • (Q *ᵥ u) := by
    rw [move, move, mulVec_sub, mulVec_smul, smul_sub, smul_smul, sub_add_eq_add_sub]
  have hw := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := ih i _ hd Q b r hQ hr
  rw [Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, hp, hm,
    scaling_spin_pair Δ l i hr] at he
  simp only [transform] at he
  rw [he, show 2 * (r * h) = r * (2 * h) by ring, Real.mul_rpow hr.le (by positivity)]
  field_simp

theorem similar_read
    (ih : ∀ i : Fin 2, Similar G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y)) (hQ : Q.transpose * Q = 1)
    (b : Point 2) (hr : 0 < r) (A : Tensor) (B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      charge Δ B * read (pair G Δ (transform Q ∘ l) (move Q b r ∘ y)) (move Q b r x) A Q (r * h) =
        scaling Δ l r / r ^ 3 * splitStress G Δ B h A x l y := by
  filter_upwards [self_mem_nhdsWithin, Splitting.eventually_injective hx] with h hh hd
  change 0 < h at hh
  have he : sample A (fun u =>
      pair G Δ (transform Q ∘ l) (move Q b r ∘ y) (move Q b r x) (Q *ᵥ u) (r * h)) =
      sample A (fun u => pair G Δ l y x u h * scaling Δ l r) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [similar_pair ih hh hQ b hr (hd k s), mul_comm (scaling Δ l r)]
  rw [splitStress_eq G Δ B hh, read, he, sample_mul, read]
  simp only [Matrix.one_mulVec, mul_pow]
  ring

theorem similar_head_at (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (A : Tensor)
    (ih : ∀ i : Fin 2, Similar G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y))
    (hQ : Q.transpose * Q = 1) (b : Point 2) (hr : 0 < r)
    (ha : ∀ x, Function.Injective (Fin.cons x (move Q b r ∘ y)) →
      AngularAt (pair G Δ (transform Q ∘ l) (move Q b r ∘ y)) x) :
    G (n + 1) (Fin.cons (.inr (Q * A * Q.transpose)) (transform Q ∘ l))
        (Fin.cons (move Q b r x) (move Q b r ∘ y)) =
      scaling Δ l r / r ^ 3 * G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) := by
  have hm : Function.Injective (Fin.cons (move Q b r x) (move Q b r ∘ y)) := by
    rw [← Fin.comp_cons]
    exact (move_injective hQ b hr).comp hx
  rw [← head_symmetric_of_polarized hg hm, symmetric_transform,
    ← head_symmetric_of_polarized hg hx]
  have ht := rotated_limit hs (transform Q ∘ l) _ _ hm (ha _ hm) (symmetricPart_symm A) hQ
  exact tendsto_nhds_unique (ht.comp (UniqueCFT.tendsto_pos_mul_zero hr))
    (((hs _ l _ _ hx _ (symmetricPart_symm A)).const_mul _).congr'
      ((similar_read ih hx hQ b hr (symmetricPart A) B).mono fun _ e => e.symm))

theorem similar_head (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (ha : Angular G Δ) (A : Tensor)
    (ih : ∀ i : Fin 2, Similar G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y))
    (hQ : Q.transpose * Q = 1) (b : Point 2) (hr : 0 < r) :
    G (n + 1) (Fin.cons (.inr (Q * A * Q.transpose)) (transform Q ∘ l))
        (Fin.cons (move Q b r x) (move Q b r ∘ y)) =
      scaling Δ l r / r ^ 3 * G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) :=
  similar_head_at hg hs A ih hx hQ b hr (ha _ _ _)

theorem similar_up_to {k : ℕ} (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B)
    (ha : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), count l < k →
      ∀ x, Function.Injective (Fin.cons x y) → AngularAt (pair G Δ l y) x) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l ≤ k → Similar G Δ l := by
  apply Splitting.induction (fun _ l => count l ≤ k → Similar G Δ l)
  · intro n c _ x hx Q b r hQ hr
    have hq := (move_injective hQ b hr).comp hx
    change G n (.inl ∘ c) (move Q b r ∘ x) = _
    rw [hm _ _ _ hq, hm _ _ _ hx]
    have hscale : scaling Δ (Sum.inl (β := Tensor) ∘ c) r = r ^ (-(n : ℝ) * Δ) := by
      simp [scaling, dimension, neg_mul]
    rw [hscale]
    exact (hk n c x hx).1 Q b r hQ hr
  · intro n l π ih hl x hx Q b r hQ hr
    have hq := (move_injective hQ b hr).comp hx
    have hscale : scaling Δ (l ∘ π) r = scaling Δ l r := by
      unfold scaling
      rw [show (∑ i, dimension (d := 2) (fun _ => Δ) ((l ∘ π) i)) =
        ∑ i, dimension (d := 2) (fun _ => Δ) (l i) from
          Equiv.sum_comp π (fun i => dimension (d := 2) (fun _ => Δ) (l i))]
    rw [← he _ _ _ hq π, ← he _ _ _ hx π, ← hscale]
    have hp : count (l ∘ π) = count l :=
      Equiv.sum_comp π (fun i => (l i).elim (fun _ => 0) (fun _ => 1) : Fin n → ℕ)
    exact ih (hp.le.trans hl) _ (hx.comp π.injective) Q b r hQ hr
  · intro n l A ih hl z hz Q b r hQ hr
    rw [← Fin.cons_self_tail z] at hz ⊢
    rw [Fin.comp_cons, Fin.comp_cons, scaling_head Δ l A hr]
    have hcount : count (Fin.cons (.inr A) l) = 1 + count l := by
      simp [count, Fin.sum_univ_succ]
    rw [hcount] at hl
    refine similar_head_at hg hs A (fun i => ih i ?_) hz hQ b hr (ha _ _ _ ?_)
    · rw [count_pair]
      omega
    · rw [count_transform]
      omega

theorem all_similarities (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l :=
  fun n l => similar_up_to (k := count l) hk hm he hg hs (fun _ _ _ _ => ha _ _ _) n l le_rfl

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
