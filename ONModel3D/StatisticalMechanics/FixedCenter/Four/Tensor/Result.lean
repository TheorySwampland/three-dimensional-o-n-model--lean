module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Finite

/-! Pass the block comparison to pointwise limits of finite Gaussian
columns. The approximating families may have different sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Filter Large.Wick
open Stiffness.Predict (read reading avg dot)
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {S : Finset τ} {i j : τ} {u b : τ → κ → ℝ}
  {G : τ × κ → τ × κ → ℝ} {C : τ → τ → ℝ}

theorem tendsto_moments {α : Type*} {l : Filter α} {G' : α → τ × κ → τ × κ → ℝ}
    (hG : ∀ x y, Tendsto (fun n => G' n x y) l (𝓝 (G x y))) (X : Finset (τ ⊕ τ)) :
    Tendsto (fun n => moments S u b (G' n) X) l (𝓝 (moments S u b G X)) := by
  refine (tendsto_finsetSum _ fun σ _ => ?_).div_const _
  exact tendsto_matching (b' := fun _ s => read (reading S u σ) b (base s))
    (Q' := fun n s t => ∑ k, ∑ m, reading S u σ (base s) k *
      G' n (base s,k) (base t,m) * reading S u σ (base t) m)
    (fun _ => tendsto_const_nhds) (fun s t =>
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun m _ =>
        ((hG (base s,k) (base t,m)).const_mul _).mul_const _) X

theorem moments_limit_le [Nonempty κ] {L : ℕ → Type*} [∀ n, Fintype (L n)]
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1)
    (H : ∀ n, τ → L n → Matrix κ κ ℝ) (A : ∀ n, τ → L n → ℝ)
    (hA : ∀ n a l, 0 ≤ A n a l)
    (hH : ∀ n a l (f : κ → ℝ),
      ∑ k, (∑ j, H n a l k j * f j)^2 ≤ A n a l ^ 2 * ∑ j, f j ^ 2)
    (hG : ∀ x y : τ × κ, Tendsto
      (fun n => ∑ l, ∑ k, H n x.1 l x.2 k * H n y.1 l y.2 k) atTop (𝓝 (G x y)))
    (hC : ∀ a b, Tendsto (fun n => ∑ l, A n a l * A n b l) atTop (𝓝 (C a b)))
    (hF : 0 < moments S u b G (S.disjSum S)) :
    moments S u b G (S.disjSum S) * (moments S u b G ((insert i S).disjSum (insert j S)) +
        moments S u b G (S.disjSum (insert i (insert j S))) -
          trail (fun a a' => 2 * C a a') j (fun T => moments S u b G (T.disjSum T)) S i) ≤
      2 * (moments S u b G (S.disjSum (insert i S)) * moments S u b G (S.disjSum (insert j S))) := by
  let G' (n : ℕ) (x y : τ × κ) := ∑ l, ∑ k, H n x.1 l x.2 k * H n y.1 l y.2 k
  let C' (n : ℕ) (a b : τ) := ∑ l, A n a l * A n b l
  have hd (X) : Tendsto (fun n => moments S u b (G' n) X) atTop (𝓝 (moments S u b G X)) :=
    tendsto_moments (G' := G') hG X
  refine le_of_tendsto_of_tendsto ((hd _).mul (((hd _).add (hd _)).sub (tendsto_trail
    (fun s t => (hC s t).const_mul 2) (fun T => hd _) j S i))) (((hd _).mul (hd _)).const_mul 2) ?_
  filter_upwards [(hd (S.disjSum S)).eventually (lt_mem_nhds hF)] with n hn
  exact moments_le (C := C' n) (G := G' n) hi hj hij hu (H n) (A n) (hA n) (hH n)
    (fun _ _ => rfl) (fun _ _ => rfl) hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
