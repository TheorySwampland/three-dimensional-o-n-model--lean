module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Input
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-! A group orbit must leave every ball about a vector that misses the closed fixed subspace. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open UniqueCFT.Geometry.Wedge (Motion)
open Light.Symmetry (Frames Inside)
open Set

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The minimum-norm point of the closed convex orbit hull is fixed by the whole group. -/
theorem fixed_in_hull (G : Subgroup (Motion H)) (x : H) :
    ∃ y ∈ closure (convexHull ℝ (Set.range fun u : G => u.val x)),
      ∀ u : G, u.val y = y := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let O : Set H := Set.range fun u : G => u.val x
  let K := closure (convexHull ℝ O)
  have hconv : Convex ℝ K := (convex_convexHull ℝ O).closure
  have hx : x ∈ K := subset_closure (subset_convexHull ℝ O ⟨1,rfl⟩)
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨x,hx⟩ isClosed_closure.isComplete hconv (0 : H)
  refine ⟨y,hy,fun u => ?_⟩
  let f := u.val.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hm : K ⊆ f ⁻¹' K := by
    refine closure_minimal (convexHull_min ?_ (hconv.linear_preimage f.toLinearMap))
      (isClosed_closure.preimage f.continuous)
    rintro _ ⟨v,rfl⟩
    exact subset_closure (subset_convexHull ℝ O ⟨u*v,rfl⟩)
  have hv : u.val y ∈ K := hm hy
  have hvmin : ‖(0 : H) - u.val y‖ = ⨅ w : K, ‖(0 : H) - (w : H)‖ := by
    calc
      _ = ‖(0 : H) - y‖ := by simp only [zero_sub, norm_neg, u.val.norm_map]
      _ = _ := hmin
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp hmin (u.val y) hv
  have hq := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hvmin y hy
  simp only [zero_sub, inner_neg_left, inner_sub_right] at hp hq
  have hsq : ‖u.val y - y‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u.val y - y)]))

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : E →ₗᵢ[ℂ] H}

/-- A closed magnetic range and framewise subgroup fixed-point bounds give uniform displacement. -/
theorem frames_of_subgroup (hspan : IsClosed (Set.range j))
    (h : ∀ r : ℝ, 0 < r → ∃ G : Subgroup (Motion H),
      (∀ u : G, u.val.toLinearIsometry.toContinuousLinearMap ∈ D ∧
        u.val Ω = Ω ∧ Inside M D r u.val) ∧
      (∀ x : H, (∀ u : G, u.val x = x) → x ∈ Set.range j)) :
    Frames Ω M j D := by
  intro x hx
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hspan.isOpen_compl x hx
  refine ⟨δ / 2, half_pos hδ, fun r hr => ?_⟩
  obtain ⟨G,hG,hfix⟩ := h r hr
  have hm : ∃ u : G, δ / 2 ≤ ‖u.val x - x‖ := by
    by_contra! hn
    obtain ⟨y,hy,hyfix⟩ := fixed_in_hull G x
    have hyball : y ∈ Metric.closedBall x (δ / 2) := by
      refine closure_minimal (convexHull_min ?_ (convex_closedBall x _)) Metric.isClosed_closedBall hy
      rintro _ ⟨u,rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hn u).le
    exact (hball (Metric.closedBall_subset_ball (half_lt_self hδ) hyball)) (hfix y hyfix)
  obtain ⟨u,hu⟩ := hm
  exact ⟨u.val,(hG u).1,(hG u).2.1,hu,(hG u).2.2,(hG (u⁻¹)).2.2⟩

theorem frames (hspan : IsClosed (Set.range j))
    (h : ∀ r : ℝ, 0 < r → ∃ G : Set (Motion H), 1 ∈ G ∧
      (∀ u ∈ G, ∀ v ∈ G, u * v ∈ G) ∧ (∀ u ∈ G, u⁻¹ ∈ G) ∧
      (∀ u ∈ G, u.toLinearIsometry.toContinuousLinearMap ∈ D ∧
        u Ω = Ω ∧ Inside M D r u) ∧
      (∀ x : H, (∀ u ∈ G, u x = x) → x ∈ Set.range j)) :
    Frames Ω M j D := by
  refine frames_of_subgroup hspan fun r hr => ?_
  obtain ⟨G,h1,hm,hi,hG,hfix⟩ := h r hr
  let S : Subgroup (Motion H) :=
    { carrier := G
      one_mem' := h1
      mul_mem' := fun hu hv => hm _ hu _ hv
      inv_mem' := fun hu => hi _ hu }
  exact ⟨S, (fun u => hG u.val u.property), fun x hx => hfix x fun u hu => hx ⟨u,hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
