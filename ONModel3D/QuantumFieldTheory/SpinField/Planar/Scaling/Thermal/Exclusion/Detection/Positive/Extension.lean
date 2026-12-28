module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Resolution

/-! An operator on a square acts trivially on all exterior degrees
of freedom. The exterior can be infinite-dimensional. Testing strong
convergence before adjoining the exterior suffices because finite
sums of product vectors are dense at each fixed lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open ContinuousLinearMap (adjoint adjoint_inner_left)
open FixedCenter.Large.Projection (lift)
open scoped InnerProductSpace Topology

/-- `W` adjoins a fixed exterior state to a vector of the square. -/
def ProductState {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : (G →L[ℝ] G) → H →L[ℝ] H) (W : G →L[ℝ] H) : Prop :=
  ∀ A v, B A (W v) = W (A v)

structure Extension (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  act : (G →L[ℝ] G) → H →L[ℝ] H
  norm : ∀ A, ‖act A‖ ≤ ‖A‖
  dual : ∀ A, adjoint (act A) = act (adjoint A)
  base : G →ₗᵢ[ℝ] H
  reference : ProductState act base.toContinuousLinearMap
  total : Dense {z | ∃ (n : ℕ) (W : Fin n → G →L[ℝ] H)
      (v : Fin n → G), (∀ j, ProductState act (W j)) ∧ z = ∑ j, W j (v j)}

namespace Extension

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (B : Extension G H)

def Local (T : H →L[ℝ] H) : Prop :=
  ∀ W, ProductState B.act W → ∀ x, T (W (adjoint B.base.toContinuousLinearMap x)) =
    W (adjoint B.base.toContinuousLinearMap (T x))

def reduce (T : H →L[ℝ] H) : (G →L[ℝ] G) :=
  (adjoint B.base.toContinuousLinearMap).comp (T.comp B.base.toContinuousLinearMap)

theorem return_base (v : G) :
    adjoint B.base.toContinuousLinearMap (B.base v) = v := by
  refine ext_inner_right ℝ fun u => ?_
  rw [adjoint_inner_left]
  exact B.base.inner_map_map v u

theorem norm_reduce (T : H →L[ℝ] H) : ‖B.reduce T‖ ≤ ‖T‖ := by
  have hb : ‖B.base.toContinuousLinearMap‖ ≤ 1 :=
    B.base.toContinuousLinearMap.opNorm_le_bound zero_le_one fun v => by
      rw [one_mul]
      exact (B.base.norm_map v).le
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem exact_of_local {T : H →L[ℝ] H} (h : B.Local T) : B.act (B.reduce T) = T := by
  refine ContinuousLinearMap.ext fun z =>
    closure_minimal ?_ (isClosed_eq (B.act (B.reduce T)).continuous T.continuous) (B.total z)
  rintro x ⟨n,W,v,hW,rfl⟩
  change B.act (B.reduce T) (∑ j, W j (v j)) = T (∑ j, W j (v j))
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := h _ (hW i) (B.base (v i))
  rw [B.return_base] at he
  exact (hW i (B.reduce T) (v i)).trans he.symm

private theorem short {T : (G →L[ℝ] G)} (h : ‖T‖ ≤ 1) (x y : H) :
    dist (B.act T x) (B.act T y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((B.act T).le_of_opNorm_le ((B.norm T).trans h) _).trans_eq (one_mul _)

theorem strong {A : ℕ → (G →L[ℝ] G)} {T : (G →L[ℝ] G)}
    (ha : ∀ n, ‖A n‖ ≤ 1) (h : ‖T‖ ≤ 1)
    (hv : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (T v))) (x : H) :
    Tendsto (fun n => B.act (A n) x) atTop (𝓝 (B.act T x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,⟨m,W,v,hW,rfl⟩,hw⟩ := B.total.exists_dist_lt x (by positivity : (0:ℝ) < ε/3)
  let y := ∑ j, W j (v j)
  have ht : Tendsto (fun n => B.act (A n) y) atTop (𝓝 (B.act T y)) := by
    simp only [y,map_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    have he (S : (G →L[ℝ] G)) := hW j S (v j)
    simp_rw [he]
    exact ((W j).continuous.tendsto _).comp (hv (v j))
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with n hn
  refine (dist_triangle _ (B.act (A n) y) _).trans_lt ?_
  refine (add_le_add (B.short (ha n) x y)
    ((dist_triangle _ (B.act T y) _).trans (add_le_add le_rfl (B.short h y x)))).trans_lt ?_
  rw [dist_comm y x]
  change dist x y < ε/3 at hw
  linarith only [hw,hn]

set_option maxHeartbeats 480000 in
theorem approximate {r : ℕ} (B : Extension (Square.Space r) H) {T : H →L[ℝ] H} (hlocal : B.Local T) (hb : ‖T‖ ≤ 1)
    (hp : ∀ f g : Test ↥(square r), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      0 ≤ ⟪B.base (lift f),T (B.base (lift g))⟫_ℝ)
    (V : Finset H) {ε : ℝ} (he : 0 < ε) :
    ∃ (K : Kernel ↥(square r)) (U : Square.Map r), FiniteRank K ∧
      Implements K U ∧ ‖U‖ ≤ 1 ∧ K.Bound 1 ∧
      ∀ x ∈ V, dist (B.act U x) (T x) < ε ∧
        dist (adjoint (B.act U) x) (adjoint T x) < ε := by
  have h : Preserves (B.reduce T) := by
    intro f g hf hg
    change 0 ≤ ⟪lift f,adjoint B.base.toContinuousLinearMap (T (B.base (lift g)))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hp f g hf hg
  obtain ⟨K,U,hk,hu,ha⟩ := realize h
  have h₀ := (B.norm_reduce T).trans hb
  have h₁ (n : ℕ) := (hk n).2.2.1.trans h₀
  have h₂ (x : H) : Tendsto (fun n => B.act (U n) x) atTop (𝓝 (T x)) := by
    have ht := B.strong h₁ h₀ hu x
    rwa [B.exact_of_local hlocal] at ht
  have h₃ (x : H) : Tendsto (fun n => adjoint (B.act (U n)) x) atTop (𝓝 (adjoint T x)) := by
    have ht := B.strong (A := fun n => adjoint (U n))
      (fun n => by rw [LinearIsometryEquiv.norm_map]; exact h₁ n)
      (T := adjoint (B.reduce T)) (by rw [LinearIsometryEquiv.norm_map]; exact h₀) ha x
    simp_rw [← B.dual,B.exact_of_local hlocal] at ht
    exact ht
  obtain ⟨n,hn⟩ := ((eventually_all_finite V.finite_toSet).mpr (fun x _ =>
    (Metric.tendsto_nhds.mp (h₂ x) ε he).and (Metric.tendsto_nhds.mp (h₃ x) ε he))).exists
  refine ⟨K n,U n,(hk n).1,(hk n).2.1,h₁ n,?_,hn⟩
  exact fun f hf => ((hk n).2.2.2 f hf).trans (mul_le_mul_of_nonneg_right h₀
    (integral_nonneg fun _ => mul_self_nonneg _))

end Extension
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
