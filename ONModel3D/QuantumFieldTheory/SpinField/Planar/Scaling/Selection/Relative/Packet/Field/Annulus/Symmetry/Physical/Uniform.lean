module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Comparison

/-! Choose a common strict two-point bound before passing to
the lattice. For each fixed contraction the sufficiently fine
rows may depend on that contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν K) {t : ℝ}

theorem crossing_bound (hp : UnitTwoPoint K Δ) (x : Point 2) {y : Point 2} (hy : 0 ≠ y)
    {C : ℝ} (hC : 2 * powerKernel Δ 0 y < C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop,
      (h.table Δ t k [.inl x] [.inr y]).re ≤ C * t^Δ := by
  have hx := Fusion.Fold.scale_zero x
  have hf : Tendsto (fun t : ℝ => 2 * powerKernel Δ (t • x) y) (𝓝[>] 0)
      (𝓝 (2 * powerKernel Δ 0 y)) :=
    (((Geometry.continuous_radius.tendsto _).comp (hx.sub_const y)).rpow_const
      (Or.inl (Geometry.radius_pos (sub_ne_zero.mpr hy)).ne')).const_mul _
  filter_upwards [self_mem_nhdsWithin,hf.eventually_lt_const hC,
    hx.eventually (eventually_ne_nhds hy)] with t ht hc he
  have hu := h.limit (P := [t • x]) (N := [y]) (by simp [he])
  rw [h.pair hp he] at hu
  filter_upwards [hu.eventually_le_const hc] with k hk
  rw [h.crossing]
  exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (le_of_lt ht) _)

theorem uniform (hp : UnitTwoPoint K Δ) (hk : Conformal K Δ)
    (ha : (A ++ B).Nodup) (ho : (0 :: (P ++ N)).Nodup) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop,
      Comparison.Bounds (h.table Δ t k) A B P N C (t^Δ) := by
  let S := 0 :: ((A ++ B) ++ (P ++ N))
  have hf := S.finite_toSet
  obtain ⟨M,hM⟩ := ((hf.prod hf).image fun p => 2 * powerKernel Δ p.1 p.2).bddAbove
  let C := max 0 M + 1
  have hC (x) (hx : x ∈ S) (y) (hy : y ∈ S) : 2 * powerKernel Δ x y < C :=
    (hM ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans_lt
      ((le_max_right 0 M).trans_lt (lt_add_one _))
  have hu (x) (hx : x ∈ A ++ B) : x ∈ S :=
    List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hv (x) (hx : x ∈ P ++ N) : x ∈ S :=
    List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A ++ B, ∀ y ∈ P ++ N, ∀ᶠ k in atTop,
      (h.table Δ t k [.inl x] [.inr y]).re ≤ C * t^Δ := by
    refine (eventually_all_finite (A ++ B).finite_toSet).mpr fun x _ =>
      (eventually_all_finite (P ++ N).finite_toSet).mpr fun y hy => ?_
    exact h.crossing_bound hp x (fun he => (List.nodup_cons.mp ho).1
      (he.symm ▸ (show y ∈ P ++ N from hy))) (hC 0 List.mem_cons_self y (hv _ hy))
  refine ⟨C,(le_max_left 0 M).trans_lt (lt_add_one _),?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with t hh ht
  have hi : ∀ᶠ k in atTop, ∀ x ∈ A, ∀ y ∈ B,
      (h.table Δ t k [.inl x] [.inl y]).re ≤ C := by
    refine (eventually_all_finite A.finite_toSet).mpr fun x hx =>
      (eventually_all_finite B.finite_toSet).mpr fun y hy => ?_
    have he : x ≠ y := (List.nodup_append.mp ha).2.2 _ hx _ hy
    exact (h.inside hp hk he ht).eventually_le_const (hC x (hu x (List.mem_append_left _ hx))
      y (hu y (List.mem_append_right _ hy)))
  have he : ∀ᶠ k in atTop, ∀ x ∈ P ++ N, ∀ y ∈ P ++ N, x ≠ y →
      (h.table Δ t k [.inr x] [.inr y]).re ≤ C := by
    refine (eventually_all_finite (P ++ N).finite_toSet).mpr fun x hx =>
      (eventually_all_finite (P ++ N).finite_toSet).mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => (h hxy).elim
    exact ((h.outside hp t hxy).eventually_le_const (hC x (hv _ hx) y (hv _ hy))).mono
      (fun _ h _ => h)
  have hc : ∀ᶠ k in atTop, ∀ x ∈ A ++ B, ∀ y ∈ P ++ N,
      (h.table Δ t k [.inl x] [.inr y]).re ≤ C * t^Δ :=
    (eventually_all_finite (A ++ B).finite_toSet).mpr fun x hx =>
      (eventually_all_finite (P ++ N).finite_toSet).mpr (hh x hx)
  filter_upwards [hi,he,hc] with k hi he hc
  refine ⟨hi,he,hc,fun y hy x hx => ?_⟩
  rw [h.reverse]
  exact hc x hx y hy

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
