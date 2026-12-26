module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Grid
import Mathlib.Tactic

/-! Bounds and moduli for one member of a family. Uniform continuity and
boundedness give an affine estimate with arbitrarily small constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Set

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι]

structure Control (b : ℝ) (f : Scalar ι) (V : Vector ι) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  space : ∀ s, s ∈ slab b → ContDiff ℝ 2 (f s)
  field : ∀ s, s ∈ slab b → ∀ i, ContDiff ℝ 1 (component V i s)
  temporal : ∀ s, s ∈ slab b → ∀ x, DifferentiableAt ℝ (fun t => f t x) s
  temporalField : ∀ s, s ∈ slab b → ∀ x i, DifferentiableAt ℝ (fun t => V t x i) s
  cont : ∀ s, s ∈ slab b → Continuous (dt f s)
  value : ∀ s, s ∈ slab b → ∀ x i, |V s x i| ≤ C
  speed : ∀ s, s ∈ slab b → ∀ x i, |dt (component V i) s x| ≤ C
  second : ∀ s, s ∈ slab b → ∀ x i j, |hess f s x i j| ≤ C
  first : ∀ s, s ∈ slab b → ∀ x i j, |jac V s x i j| ≤ C

structure Modulus (b : ℝ) (f : Scalar ι) (V : Vector ι) (ε K : ℝ) : Prop where
  pos : 0 < ε
  nonneg : 0 ≤ K
  temporal : ∀ s t, s ∈ slab b → t ∈ slab b → ∀ x y,
    |dt f t y - dt f s x| ≤ ε + K * (|t - s| + ‖y - x‖)
  second : ∀ s, s ∈ slab b → ∀ x y i j,
    |hess f s y i j - hess f s x i j| ≤ ε + K * ‖y - x‖
  first : ∀ s, s ∈ slab b → ∀ x y i j,
    |jac V s y i j - jac V s x i j| ≤ ε + K * ‖y - x‖

private theorem affine_bound {x y C ε δ r : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (h : r ≤ δ → |y - x| ≤ ε) :
    |y - x| ≤ ε + (2 * C / δ) * r := by
  have hc := (abs_nonneg x).trans hx
  rcases le_total r δ with he | he
  · exact (h he).trans (le_add_of_nonneg_right (by positivity))
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * C / δ)
  rw [div_mul_cancel₀ _ hδ.ne'] at ht
  linarith [abs_sub y x]

variable {b : ℝ} {a : Θ → Scalar ι} {Z : Θ → Vector ι}

namespace Regular

variable (h : Regular b a Z)
include h

theorem continuous_dt (θ : Θ) {s : ℝ} (hs : s ∈ slab b) : Continuous (dt (a θ) s) := by
  refine Metric.continuous_iff.mpr fun x ε he => ?_
  obtain ⟨δ,hδ,hu⟩ := h.uniform (ε / 2) (half_pos he)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  have hr : |s - s| + ‖y - x‖ ≤ δ := by simpa using hy.le
  exact (hu θ s s hs hs x y hr).1.trans_lt (half_lt_self he)

theorem controls : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, Control b (a θ) (Z θ) C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C,hC,fun θ => ⟨hC,h.space θ,h.field θ,h.temporal θ,h.temporalField θ,
    fun _ hs => h.continuous_dt θ hs,?_,?_,?_,?_⟩⟩
  · exact fun s hs x i => ((hb θ s hs x).2 i).1
  · exact fun s hs x i => ((hb θ s hs x).2 i).2.1
  · exact fun s hs x i j => (((hb θ s hs x).2 i).2.2 j).1
  · exact fun s hs x i j => (((hb θ s hs x).2 i).2.2 j).2

theorem moduli {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ, Modulus b (a θ) (Z θ) ε K := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨δ,hδ,hu⟩ := h.uniform ε he
  have hk : 0 ≤ 2 * C / δ := by positivity
  refine ⟨_,hk,fun θ => ⟨he,hk,?_,?_,?_⟩⟩
  · intro s t hs ht x y
    exact affine_bound he hδ (by positivity) (hb θ s hs x).1 (hb θ t ht y).1
      (fun hr => (hu θ s t hs ht x y hr).1)
  · intro s hs x y i j
    exact affine_bound he hδ (norm_nonneg _) (((hb θ s hs x).2 i).2.2 j).1
      (((hb θ s hs y).2 i).2.2 j).1 (fun hr =>
        ((hu θ s s hs hs x y (by simpa using hr)).2 i j).1)
  · intro s hs x y i j
    exact affine_bound he hδ (norm_nonneg _) (((hb θ s hs x).2 i).2.2 j).2
      (((hb θ s hs y).2 i).2.2 j).2 (fun hr =>
        ((hu θ s s hs hs x y (by simpa using hr)).2 i j).2)

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
