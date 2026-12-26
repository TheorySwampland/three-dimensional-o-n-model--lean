module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Inverse

/-! A concrete finite matrix decomposition supplies the columns for the
real-vector Wick comparison. No limit or lower bound on the individual
scalar coefficients is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Filter Large.Wick
open Stiffness.Predict (read reading avg dot)
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {S : Finset τ} {i j : τ} {u b : τ → κ → ℝ}
  {G : τ × κ → τ × κ → ℝ} {C : τ → τ → ℝ}

/-- The covariance bound for a finite family of real block columns. -/
theorem moments_le [Nonempty κ] {L : Type*} [Fintype L]
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1)
    (H : τ → L → Matrix κ κ ℝ) (A : τ → L → ℝ)
    (hA : ∀ a l, 0 ≤ A a l)
    (hH : ∀ a l (f : κ → ℝ), ∑ k, (∑ j, H a l k j * f j)^2 ≤ A a l ^ 2 * ∑ j, f j ^ 2)
    (hG : ∀ x y, G x y = ∑ l, ∑ k, H x.1 l x.2 k * H y.1 l y.2 k)
    (hC : ∀ a b, C a b = ∑ l, A a l * A b l)
    (hF : 0 < moments S u b G (S.disjSum S)) :
    moments S u b G (S.disjSum S) * (moments S u b G ((insert i S).disjSum (insert j S)) +
        moments S u b G (S.disjSum (insert i (insert j S))) -
          trail (fun a a' => 2 * C a a') j (fun T => moments S u b G (T.disjSum T)) S i) ≤
      2 * (moments S u b G (S.disjSum (insert i S)) * moments S u b G (S.disjSum (insert j S))) := by
  let y (l : L) : Column τ κ :=
    ⟨fun a => A a l, fun a => H a l, fun a => hA a l, fun a => hH a l⟩
  let Z := (univ : Finset L).toList.map y
  have hg : kernel Z = G := by
    funext x z
    rw [kernel, hG]
    unfold Z
    rw [List.map_map]
    exact sum_map_toList _ _
  have hc : price Z = C := by
    funext a a'
    rw [price, blend_eq_sum, hC]
    unfold Z
    rw [List.map_map, List.map_map]
    exact sum_map_toList _ _
  rw [← hg] at hF
  rw [← hg, ← hc]
  exact moments_kernel_le hi hj hij hu Z hF

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
